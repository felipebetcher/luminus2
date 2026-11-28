//! The blocks of a run that stood: each block its check admitted, and
//! the block of each shape.
//!
//! A block stands when the check that wrote it ends with nothing refused
//! (`luminus_elaborator`, `definition.rs`). What is admitted here is held
//! against what the check kept, and nothing is walked again: every block
//! it imports stood; what it states it read in a role is the member the
//! rows of its scope answer, for every row its rules asked; and the
//! levels it states, which the check kept as its rules asked them
//! (`facts.rs`), stand with the ranks found (`level.rs`, `check_table`).
//! A block admitted comes back as an `Admitted`, which nothing else
//! makes: what reads only blocks that stood takes an `Admitted`.
//!
//! Time: O(1) expected for each import, to see that its block stood,
//! O(the rows asked) for what the block states it read, and the check of
//! its table; nothing costs in how many blocks stood before. Space: one
//! entry for each block admitted and each shape.

use std::sync::{Arc, Mutex};

use luminus_structures::Map;
use luminus_terms::{Block, Form, Known, Member, Read, Shape, Site, Stating, Target, Term};

use crate::rules::facts::LevelsKept;
use crate::rules::level::check_table;
use crate::rules::rules_in_force::{Rule, Symbol};
use crate::rules::run::{Limits, Wrong};
use crate::rules::stated::{RowsInForce, StatedRow};

/// What a block states it reads beside what its terms mention: the
/// mention of each member stated, by the role it is stated in and the
/// member it names (`Known::stating`), the lemma of a rule naming itself.
struct Stated {
    mentions: crate::rules::known::StatedReads,
}

impl Stated {
    /// Reads what a block states it read. Each is the mention of a
    /// member of another block, which stood before this one, so no rule
    /// is read inside the block of its own lemma and no proof rests on
    /// the rule it proves. O(the left sides of the rules).
    ///
    /// # Errors
    ///
    /// `NoRule` where a mention stated is of a member of the block, or
    /// of one that states no rule and is stated no role a rule asks for.
    fn of(block: &Block) -> Result<Self, Wrong> {
        let mut stated = Self {
            mentions: Map::default(),
        };
        for &mention in block.rules() {
            let Some((lemma, member)) = stated_member(block, mention) else {
                return Err(Wrong::NoRule);
            };
            if let Some(row) = role_of(lemma, member) {
                stated
                    .mentions
                    .insert(row, (mention, Symbol::of(lemma, member)));
                continue;
            }
            let rule = Rule::read(lemma, member).ok_or(Wrong::NoRule)?;
            // A rule with a condition is read by no conversion, so no
            // block states it.
            if !rule.read_by_conversion() {
                return Err(Wrong::NoRule);
            }
            let symbol = Symbol::of(lemma, member);
            stated
                .mentions
                .insert((Stating::Rule, Some(symbol)), (mention, symbol));
        }
        Ok(stated)
    }

    /// Refuses a block that states otherwise than the rows its rules
    /// asked answer: a mention of another member, or one where none
    /// answers. One that states none where a member answers is read as
    /// `known.rs`, `stated_read`, says. Every row asked is in `asked`, an
    /// attempt given up included, so no rule can answer this for the
    /// block by what it does with a refusal. O(the rows asked).
    fn as_read(&self, rows: RowsInForce<'_>, asked: &[StatedRow]) -> Result<(), Refused> {
        for &row in asked {
            let StatedRow::Stating(stating, named) = row else {
                continue;
            };
            let answered = rows
                .member(row)
                .map(|(block, member)| Symbol::of(block, member));
            let stated = self
                .mentions
                .get(&(stating, named))
                .map(|&(_, member)| member);
            if stated.is_some() && answered != stated {
                return Err(Refused {
                    member: None,
                    reason: Wrong::NotStatedAsRead,
                });
            }
        }
        Ok(())
    }
}

/// The member a mention a block states it read names: one of another
/// block, or none.
fn stated_member(block: &Block, mention: Term) -> Option<(&Arc<Block>, Member)> {
    let Form::Mention(Target::Imported(import), _) = block.form(mention) else {
        return None;
    };
    Some(block.imported(import))
}

/// The role a member is stated in that a rule asks it by, and the member
/// that role names (`Known::stating`); none for a lemma of a rule.
fn role_of(lemma: &Arc<Block>, member: Member) -> Option<(Stating, Option<Symbol>)> {
    let (stating, named) = lemma.known(member).and_then(Known::stating)?;
    let named = named.map(|named| {
        let (of, named) = crate::rules::rules_in_force::named(lemma, named);
        Symbol::of(of, named)
    });
    Some((stating, named))
}

/// A block of the run that stood. Only `Admissions` makes one.
#[derive(Clone, Debug)]
pub struct Admitted {
    block: Arc<Block>,
}

impl Admitted {
    #[must_use]
    pub fn block(&self) -> &Arc<Block> {
        &self.block
    }
}

/// Why a block is not admitted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused {
    /// The member that does not stand; none where the block itself does
    /// not.
    pub member: Option<Member>,
    pub reason: Wrong,
}

/// What the admission of a block answers.
pub struct Shown {
    /// The block, shared from here on. It states the levels its check
    /// kept where it is admitted, so that whoever goes on to the blocks
    /// after it reads them.
    pub block: Arc<Block>,
    pub admitted: Result<Admitted, Refused>,
    /// Where the reason is `Level`: the site of the block that the fact
    /// which cannot stand names.
    pub blamed: Option<Site>,
}

/// The blocks the admissions of a run admitted, frozen: shared by `Arc`
/// with no lock, and read beneath the set of a later run
/// (`Admissions::over`).
#[derive(Clone, Default)]
pub struct AdmittedBlocks {
    blocks: Arc<Map<usize, Arc<Block>>>,
    shapes: Arc<Shapes>,
}

/// The block of each shape admitted (`Admissions::admit_shape`), by its
/// shape and what its proposer adds to the key.
type Shapes = Map<(Shape, Vec<u8>), Arc<Block>>;

impl AdmittedBlocks {
    /// Whether these are the blocks of another value: one freeze. O(1).
    #[must_use]
    pub fn same(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.blocks, &other.blocks)
    }
}

/// The blocks of a run that stood, and the bounds each check of the run
/// runs within. Every thread of a run holds one, and all of them admit
/// into one set.
pub struct Admissions {
    /// The blocks admitted, by their address, which each entry keeps
    /// alive and so its own. Every thread of a run shares them.
    admitted: Arc<Mutex<Map<usize, Arc<Block>>>>,
    /// The block of each shape admitted in the run, shared as the blocks
    /// are.
    shapes: Arc<Mutex<Shapes>>,
    /// The blocks admitted before the run, read beneath its own.
    beneath: AdmittedBlocks,
    limits: Limits,
}

impl Admissions {
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self::over(&AdmittedBlocks::default(), limits)
    }

    /// Admissions into a set of their own, which read the blocks given
    /// as admitted beneath them: a run over what an earlier run admitted,
    /// whose own blocks go with it.
    #[must_use]
    pub fn over(beneath: &AdmittedBlocks, limits: Limits) -> Self {
        Self {
            admitted: Arc::default(),
            shapes: Arc::default(),
            beneath: beneath.clone(),
            limits,
        }
    }

    /// The admissions of another thread of the run: they admit into the
    /// same set of blocks.
    #[must_use]
    pub fn beside(&self) -> Self {
        Self {
            admitted: Arc::clone(&self.admitted),
            shapes: Arc::clone(&self.shapes),
            beneath: self.beneath.clone(),
            limits: self.limits,
        }
    }

    /// What these admissions, those beside them and the blocks beneath
    /// them admitted, frozen. O(the blocks).
    #[must_use]
    pub fn finish(&self) -> AdmittedBlocks {
        let admitted = self.admitted.lock().expect("no admission panics");
        let mut blocks = (*self.beneath.blocks).clone();
        blocks.extend(
            admitted
                .iter()
                .map(|(key, block)| (*key, Arc::clone(block))),
        );
        let mut shapes = (*self.beneath.shapes).clone();
        let own = self.shapes.lock().expect("no admission panics");
        shapes.extend(
            own.iter()
                .map(|(key, block)| (key.clone(), Arc::clone(block))),
        );
        AdmittedBlocks {
            blocks: Arc::new(blocks),
            shapes: Arc::new(shapes),
        }
    }

    /// The blocks these admissions read beneath their own.
    #[must_use]
    pub fn beneath(&self) -> &AdmittedBlocks {
        &self.beneath
    }

    /// The bounds each check of the run runs within.
    #[must_use]
    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// Admits a block its elaboration checked: every block it imports is
    /// admitted; each member it states it read in a role is the one the
    /// rows of its scope (`rows`) answer, for every row its rules asked
    /// (`asked`); it states what the check kept of its levels, `sites`
    /// giving for each site it was written with the site it has, and the
    /// ranks stand with every fact. It is admitted from here on. Nothing
    /// is walked again.
    pub fn admit_elaborated(
        &mut self,
        block: Block,
        (rows, asked): (RowsInForce<'_>, &[StatedRow]),
        levels: Option<LevelsKept>,
        sites: &[Option<Site>],
    ) -> Shown {
        // What the block states it read in a role is as the rows
        // answered.
        let read = |block: &Block| match Stated::of(block) {
            Ok(stated) => stated.as_read(rows, asked),
            Err(reason) => Err(Refused {
                member: None,
                reason,
            }),
        };
        self.admit_checked(block, read, levels, sites)
    }

    /// The block of a shape (a `type` that nothing binds,
    /// `language/syntax.md`, A `type` inside another value) admitted in
    /// the run or beneath it, where one of the same shape, with the same
    /// `extra`, stands: the block that is the shape's. `extra` is what the
    /// proposer adds to the key, compared and never read. O(the words of
    /// the block), to read and compare its shape.
    #[must_use]
    pub fn held_shape(&self, block: &Block, extra: &[u8]) -> Option<Shown> {
        let key = (block.shape(), extra.to_vec());
        let held = match self.beneath.shapes.get(&key) {
            Some(held) => Arc::clone(held),
            None => Arc::clone(self.shapes.lock().expect("no admission panics").get(&key)?),
        };
        Some(Shown {
            block: Arc::clone(&held),
            admitted: Ok(Admitted { block: held }),
            blamed: None,
        })
    }

    /// Admits a block that is its shape, which the elaboration that wrote
    /// it checked, as `admit_elaborated` admits a block, stating the
    /// levels `levels` gives (`Check::levels_set_apart`). One that stands
    /// is that shape's from here on, where no thread admitted the shape
    /// meanwhile: the first kept is the shape's, and is the answer. A
    /// refused block is not kept, so each that is shown again is refused
    /// again: the same words get the same answer, whoever shows them
    /// first. O(the words of the block), and the check of the table.
    pub fn admit_shape(
        &mut self,
        block: Block,
        extra: Vec<u8>,
        levels: Option<LevelsKept>,
        sites: &[Option<Site>],
    ) -> Shown {
        let key = (block.shape(), extra);
        // A shape states no role: the rows its rules asked are the block's
        // that wrote it, held against what that block states.
        let read = |block: &Block| {
            Stated::of(block).map(|_| ()).map_err(|reason| Refused {
                member: None,
                reason,
            })
        };
        let shown = self.admit_checked(block, read, levels, sites);
        if shown.admitted.is_err() {
            return shown;
        }
        let mut shapes = self.shapes.lock().expect("no admission panics");
        let kept = Arc::clone(
            shapes
                .entry(key)
                .or_insert_with(|| Arc::clone(&shown.block)),
        );
        Shown {
            block: Arc::clone(&kept),
            admitted: Ok(Admitted { block: kept }),
            blamed: None,
        }
    }

    /// Admits a block whose terms a check typed: every block it imports
    /// is admitted, what it states it read holds (`read`), and it states
    /// the levels the check kept, by the sites the block keeps, which
    /// stand with the ranks given. O(the imports), what `read` costs, and
    /// the check of the table.
    fn admit_checked(
        &mut self,
        mut block: Block,
        read: impl FnOnce(&Block) -> Result<(), Refused>,
        levels: Option<LevelsKept>,
        sites: &[Option<Site>],
    ) -> Shown {
        let known = |block: &Arc<Block>| Arc::as_ptr(block) as usize;
        let refused = |reason| Refused {
            member: None,
            reason,
        };
        let frozen_site = |site: Site| sites.get(site.index()).copied().flatten();
        let all = {
            let admitted = self.admitted.lock().expect("no admission panics");
            block.imports().all(|import| {
                let key = known(import);
                admitted.contains_key(&key) || self.beneath.blocks.contains_key(&key)
            })
        };
        let read = match all {
            true => read(&block),
            false => Err(refused(Wrong::NotAdmitted)),
        };
        if let Err(refused) = read {
            return Shown {
                block: Arc::new(block),
                admitted: Err(refused),
                blamed: None,
            };
        }
        let mut blamed = None;
        let stated = match levels {
            None => Ok(()),
            Some(kept) => {
                blamed = kept.blamed.and_then(frozen_site);
                match kept.recorded {
                    Ok(recorded) => {
                        recorded.renumbered(sites).state(&mut block);
                        check_table(&block).map_err(refused)
                    }
                    Err((reason, site)) => {
                        blamed = site.and_then(frozen_site).or(blamed);
                        Err(refused(reason))
                    }
                }
            }
        };
        let block = Arc::new(block);
        let admitted = stated.map(|()| {
            let mut admitted = self.admitted.lock().expect("no admission panics");
            admitted.insert(known(&block), Arc::clone(&block));
            Admitted {
                block: Arc::clone(&block),
            }
        });
        let blamed = match &admitted {
            Err(refused) if refused.reason == Wrong::Level => blamed,
            _ => None,
        };
        Shown {
            block,
            admitted,
            blamed,
        }
    }
}

impl Default for Admissions {
    fn default() -> Self {
        Self::new(Limits::default())
    }
}
