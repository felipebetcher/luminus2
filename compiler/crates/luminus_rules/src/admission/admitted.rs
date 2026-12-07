//! The blocks of a run that stood: each block its check admitted, and
//! the block of each shape.
//!
//! A block stands when the check that wrote it ends with every judgment
//! it owes standing (`ends.rs`, `Judged::admit`). What is admitted here is held
//! against what the check kept, and nothing is walked again: every block
//! it imports stood; what it states it read in a role is the member the
//! rows of its scope answer, for every row its rules asked; and the
//! levels it states, which the check kept as its rules asked them,
//! stand with the ranks found (`luminus_universe_levels`, `LevelsKept::state`);
//! and each lemma it holds that states a rule of computation is one
//! (`rule_stands`), with the rules in force where it is declared and
//! the order of the definitions of the program (`Lemmas`), so no block
//! stands over a lemma that states none. A block admitted comes back as
//! an `Admitted`, which nothing else makes: what reads only blocks that
//! stood takes an `Admitted`.
//!
//! The admissions of one module keep apart what they admitted, and the
//! shapes they took from the run (`Admissions::own`), so a later run that
//! takes the module checked stands on its blocks as admitted
//! (`Admissions::stand_on`) and walks none of them again.
//!
//! Time: O(1) expected for each import, to see that its block stood,
//! O(the rows asked) for what the block states it read, the check of
//! its table, and for each lemma that states a rule what `rule_stands`
//! costs, which reads the rules on the heads its sides name and the
//! rank of each member they name, never the blocks it imports whole;
//! nothing costs in how many blocks stood before; O(the blocks and the
//! shapes) of a module to stand on it. Space: one entry for each block
//! admitted and each shape, and again in the admissions of its module.

use std::sync::{Arc, Mutex};

use luminus_structures::Map;
use luminus_terms::{Block, Known, Member, Reached, Read, Shape, Site, Stating, Target, Term};

use luminus_rules_block_in_work::rules_in_force::{Rule, Rules, RulesByBlock, Symbol};
use luminus_rules_block_in_work::run::{Limits, Wrong};
use luminus_rules_block_in_work::stated::{RowsInForce, StatedRow};
use luminus_rules_writer::rule_stands::{Rank, RuleRefused, Stood, rule_stands};
use luminus_universe_levels::{LevelsKept, Of};

/// What a block states it reads beside what its terms mention: the
/// mention of each member stated, by the role it is stated in and the
/// member it names (`Known::stating`), the lemma of a rule naming itself.
struct Stated {
    // tidy(table): no answer: the mention of each member a block states, by its role and the member
    // it names, read off the block
    mentions: crate::known::StatedReads,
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
    /// answers; and one that asked a row a role of the run answers that
    /// none answered (`RowsInForce::member`). One that states none where a member answers is read as
    /// `known.rs`, `stated_read`, says. Every row asked is in `asked`, an
    /// attempt given up included, so no rule can answer this for the
    /// block by what it does with a refusal. O(the rows asked).
    fn as_read(&self, rows: RowsInForce<'_>, asked: &[StatedRow]) -> Result<(), Refused> {
        for &row in asked {
            let StatedRow::Stating(stating, named) = row else {
                continue;
            };
            // A row a role of the run answers that none answered here
            // was refused where it was asked.
            let answered = rows
                .member(row)
                .map_err(|unanswered| Refused {
                    member: None,
                    reason: unanswered.into(),
                })?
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
    let Some((Target::Imported(import), _)) = block.form(mention).mention() else {
        return None;
    };
    Some(block.imported(import))
}

/// The role a member is stated in that a rule asks it by, and the member
/// that role names (`Known::stating`); none for a lemma of a rule.
fn role_of(lemma: &Arc<Block>, member: Member) -> Option<(Stating, Option<Symbol>)> {
    let (stating, named) = lemma.known(member).and_then(Known::stating)?;
    let named = named.map(|named| {
        let (of, named) = luminus_rules_block_in_work::rules_in_force::named(lemma, named);
        Symbol::of(of, named)
    });
    Some((stating, named))
}

/// A block of the run that stood. Only `Admissions` makes one, from a
/// check that ended (`Judged::admit`, `Check::shape_apart`).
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
    /// The rule each lemma of the block states, in the order of its
    /// members, where it is admitted.
    pub rules: Vec<Stood>,
    /// Where the reason is `NoRule`: the lemma that states no rule, and
    /// why.
    pub no_rule: Option<(Member, RuleRefused)>,
}

/// What the lemmas of a block are asked against (`rule_stands`), which
/// no block holds: the rules of the lemmas of its file before it, those
/// of the module of each block of another file, and where each block it
/// reads stands in the order of the program, which whoever proposes the
/// block reads of the modules of the run.
pub struct Lemmas<'a> {
    /// The rules of the lemmas of the file, before the block.
    pub file: &'a Rules,
    /// The rules of the module of each block of another file.
    // tidy(table): no answer: the rules of the module of each block of another file, as whoever
    // proposes the block gives them
    pub beyond: &'a RulesByBlock,
    /// The module of the file, as its height and its name.
    pub module: (u32, Arc<str>),
    /// The place of each block of the file before this one, by its
    /// address; this one is next.
    // tidy(table): no answer: the place of each block of the file before this one
    pub file_blocks: &'a Map<usize, u32>,
    /// The module and the place among its blocks of each block of
    /// another module the block reads, by its address. A block of no
    /// module, the block of a shape, is first in none.
    // tidy(table): no answer: the module and the place of each block of another module the block
    // reads
    pub elsewhere: Map<usize, ((u32, Arc<str>), u32)>,
}

impl Lemmas<'_> {
    /// Asks each lemma of a block that states a rule whether it is one,
    /// each with the rules of those before it in the block beside the
    /// file's (`rule_stands`); a rule is stated in the file of the head
    /// of its left side. Gives the rules, or the first lemma that states
    /// none.
    fn stand(
        &self,
        block: &Arc<Block>,
        limits: Limits,
    ) -> Result<Vec<Stood>, (Member, RuleRefused)> {
        let address = Arc::as_ptr(block) as usize;
        let own = |symbol: Symbol| {
            let at = symbol.block();
            at == 0 || at == address || self.file_blocks.contains_key(&at)
        };
        // A definition stands above those of the modules before its own
        // in the order of the modules, then above those of the blocks
        // before its own.
        let next = self.file_blocks.len() as u32;
        let precedence = |of: &Arc<Block>, member: Member| -> Rank {
            let at = Arc::as_ptr(of) as usize;
            let (module, place) = match self.file_blocks.get(&at) {
                _ if at == address => (self.module.clone(), next),
                Some(place) => (self.module.clone(), *place),
                None => self
                    .elsewhere
                    .get(&at)
                    .cloned()
                    .unwrap_or_else(|| ((0, Arc::from("")), 0)),
            };
            let defined = of.written(member).map_or(0, |written| written.defined);
            (module, place, defined)
        };
        let mut in_block = self.file.clone();
        let mut rules = Vec::new();
        for member in block.members() {
            if !Rule::is_stated(block, member) {
                continue;
            }
            let stood = rule_stands(
                block,
                member,
                &in_block,
                self.beyond,
                &own,
                &precedence,
                limits,
            )
            .map_err(|refused| (member, refused))?;
            if !own(stood.rule.head()) {
                return Err((member, RuleRefused::OfAnotherFile));
            }
            in_block = in_block.with(Arc::clone(&stood.rule));
            if let Some(order) = &stood.order {
                in_block = in_block.ordered(Arc::clone(order));
            }
            rules.push(stood);
        }
        Ok(rules)
    }
}

/// The blocks the admissions of a run admitted, frozen: shared by `Arc`
/// with no lock, and read beneath the set of a later run
/// (`Admissions::over`).
#[derive(Clone, Default)]
pub struct AdmittedBlocks {
    // tidy(table): no answer: the blocks a run admitted, frozen
    blocks: Arc<Map<usize, Arc<Block>>>,
    // tidy(table): no answer: the block of each shape a run admitted, frozen
    shapes: Arc<Shapes>,
}

/// The block of each shape admitted (`Admissions::admit_shape`), by its
/// shape, which holds the names of its constructors.
type Shapes = Map<Shape, Arc<Block>>;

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
    // tidy(table): no answer: the blocks admitted in the run, by their address
    admitted: Arc<Mutex<Map<usize, Arc<Block>>>>,
    /// The block of each shape admitted in the run, shared as the blocks
    /// are.
    // tidy(table): no answer: the block of each shape admitted in the run
    shapes: Arc<Mutex<Shapes>>,
    /// The blocks admitted before the run, read beneath its own.
    beneath: AdmittedBlocks,
    limits: Limits,
    /// What these admissions alone admitted, and each shape they took
    /// from the run, which the blocks they admitted may mention: what a
    /// later run stands on where it takes the module these were the
    /// admissions of (`own`, `stand_on`).
    own: Own,
}

/// The blocks and the shapes one admissions of a run admitted or took
/// from the run.
#[derive(Default)]
struct Own {
    // tidy(table): no answer: the blocks one admissions of a run admitted
    blocks: Map<usize, Arc<Block>>,
    // tidy(table): no answer: the shapes one admissions of a run admitted or took from the run
    shapes: Shapes,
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
            own: Own::default(),
        }
    }

    /// The admissions of another thread of the run: they admit into the
    /// same set of blocks, and keep apart what they admit (`own`).
    #[must_use]
    pub fn beside(&self) -> Self {
        Self {
            admitted: Arc::clone(&self.admitted),
            shapes: Arc::clone(&self.shapes),
            beneath: self.beneath.clone(),
            limits: self.limits,
            own: Own::default(),
        }
    }

    /// What these admissions alone admitted, frozen, with each shape they
    /// took from the run: every block the blocks they admitted mention
    /// that is not beneath the run or in the modules below theirs. O(the
    /// blocks and the shapes).
    #[must_use]
    pub fn own(&self) -> AdmittedBlocks {
        AdmittedBlocks {
            blocks: Arc::new(self.own.blocks.clone()),
            shapes: Arc::new(self.own.shapes.clone()),
        }
    }

    /// Stands the run on blocks an earlier run admitted (`own`): they are
    /// admitted in this run from here on, as they were in theirs. Refused,
    /// and nothing changed, where a shape they hold is another block's in
    /// this run, since a shape is one block in a run (`admit_shape`).
    /// O(the blocks and the shapes given).
    #[must_use]
    pub fn stand_on(&self, earlier: &AdmittedBlocks) -> bool {
        let mut shapes = self.shapes.lock().expect("no admission panics");
        let one = earlier.shapes.iter().all(|(key, block)| {
            let held = self.beneath.shapes.get(key).or_else(|| shapes.get(key));
            held.is_none_or(|held| Arc::ptr_eq(held, block))
        });
        if !one {
            return false;
        }
        for (key, block) in earlier.shapes.iter() {
            shapes
                .entry(key.clone())
                .or_insert_with(|| Arc::clone(block));
        }
        let mut admitted = self.admitted.lock().expect("no admission panics");
        for (key, block) in earlier.blocks.iter() {
            admitted.entry(*key).or_insert_with(|| Arc::clone(block));
        }
        true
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

    /// Admits a block its check wrote, once every judgment it owes where
    /// it ends stood (`ends.rs`, `Judged::admit`): every block it imports
    /// is admitted; each member it states it read in a role is the one
    /// the rows of its scope (`rows`) answer, for every row its rules
    /// asked (`asked`); it states what the check kept of its levels,
    /// `sites` giving for each site it was written with the site it has,
    /// and what it reaches of the groups set apart, and the ranks stand
    /// with every fact; and each lemma it holds states a rule
    /// (`Lemmas::stand`). It is admitted from here on. Nothing is walked
    /// again.
    pub(in crate::admission) fn admit_block(
        &mut self,
        block: Block,
        (rows, asked): (RowsInForce<'_>, &[StatedRow]),
        levels: LevelsKept,
        sites: (&[Option<Site>], &Reached),
        lemmas: &Lemmas<'_>,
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
        let limits = self.limits;
        let stand = |block: &Arc<Block>| lemmas.stand(block, limits);
        self.admit_checked(block, read, levels, sites, (Of::Block, stand))
    }

    /// The block of a shape (a `type` that nothing binds,
    /// `language/syntax.md`, A `type` inside another value) admitted in
    /// the run or beneath it, where one of the same shape stands, the
    /// names of its constructors among it: the block that is the shape's.
    /// O(the words of the block), to read and compare its shape.
    #[must_use]
    pub(in crate::admission) fn held_shape(&mut self, block: &Block) -> Option<Shown> {
        let key = block.shape();
        let held = match self.beneath.shapes.get(&key) {
            Some(held) => Arc::clone(held),
            None => {
                let held = Arc::clone(self.shapes.lock().expect("no admission panics").get(&key)?);
                self.own
                    .blocks
                    .insert(Arc::as_ptr(&held) as usize, Arc::clone(&held));
                self.own.shapes.insert(key, Arc::clone(&held));
                held
            }
        };
        Some(Shown {
            block: Arc::clone(&held),
            admitted: Ok(Admitted { block: held }),
            blamed: None,
            rules: Vec::new(),
            no_rule: None,
        })
    }

    /// Admits a block that is its shape, which the check that wrote it
    /// set apart (`ends.rs`, `Check::shape_apart`), as `admit_block`
    /// admits a block, stating the levels `levels` gives
    /// (`Check::levels_set_apart`). One that stands
    /// is that shape's from here on, where no thread admitted the shape
    /// meanwhile: the first kept is the shape's, and is the answer. A
    /// refused block is not kept, so each that is shown again is refused
    /// again: the same words get the same answer, whoever shows them
    /// first. A shape states no read: the rows its rules asked are the
    /// block's that wrote it, held against what that block states
    /// (`luminus_terms`, `freeze_group`). O(the words of the block), and
    /// the check of the table.
    pub(in crate::admission) fn admit_shape(
        &mut self,
        block: Block,
        levels: LevelsKept,
        sites: (&[Option<Site>], &Reached),
    ) -> Shown {
        let key = block.shape();
        // A shape states no rule: its group holds no lemma's statement.
        let stand = |_: &Arc<Block>| Ok(Vec::new());
        let shown = self.admit_checked(block, |_| Ok(()), levels, sites, (Of::Shape, stand));
        if shown.admitted.is_err() {
            return shown;
        }
        let mut shapes = self.shapes.lock().expect("no admission panics");
        let kept = Arc::clone(
            shapes
                .entry(key.clone())
                .or_insert_with(|| Arc::clone(&shown.block)),
        );
        drop(shapes);
        self.own
            .blocks
            .insert(Arc::as_ptr(&kept) as usize, Arc::clone(&kept));
        self.own.shapes.insert(key, Arc::clone(&kept));
        Shown {
            block: Arc::clone(&kept),
            admitted: Ok(Admitted { block: kept }),
            blamed: None,
            rules: Vec::new(),
            no_rule: None,
        }
    }

    /// Admits a block whose terms a check typed: every block it imports
    /// is admitted, what it states it read holds (`read`), it states the
    /// levels the check kept, by the sites the block keeps, which stand
    /// with the ranks given, and its lemmas state rules (`stand`).
    /// O(the imports), what `read` and `stand` cost, and the check of
    /// the table.
    fn admit_checked(
        &mut self,
        mut block: Block,
        read: impl FnOnce(&Block) -> Result<(), Refused>,
        levels: LevelsKept,
        (sites, reached): (&[Option<Site>], &Reached),
        (of, stand): (
            Of,
            impl FnOnce(&Arc<Block>) -> Result<Vec<Stood>, (Member, RuleRefused)>,
        ),
    ) -> Shown {
        let known = |block: &Arc<Block>| Arc::as_ptr(block) as usize;
        let refused = |reason| Refused {
            member: None,
            reason,
        };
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
                rules: Vec::new(),
                no_rule: None,
            };
        }
        let mut blamed = None;
        let stated = levels
            .state(&mut block, sites, reached, of)
            .map_err(|(reason, site)| {
                blamed = site;
                refused(Wrong::of_levels(reason))
            });
        let block = Arc::new(block);
        let mut no_rule = None;
        let rules = stated.and_then(|()| {
            stand(&block).map_err(|(member, refused)| {
                no_rule = Some((member, refused));
                Refused {
                    member: Some(member),
                    reason: Wrong::NoRule,
                }
            })
        });
        let (stated, rules) = match rules {
            Ok(rules) => (Ok(()), rules),
            Err(refused) => (Err(refused), Vec::new()),
        };
        let admitted = stated.map(|()| {
            let mut admitted = self.admitted.lock().expect("no admission panics");
            admitted.insert(known(&block), Arc::clone(&block));
            self.own.blocks.insert(known(&block), Arc::clone(&block));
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
            rules,
            no_rule,
        }
    }
}

impl Default for Admissions {
    fn default() -> Self {
        Self::new(Limits::default())
    }
}
