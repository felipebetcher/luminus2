//! The reads of a record: each way the elaboration of its block depended
//! on what is outside it, with the hash of what it gave.
//!
//! A read is a question and the hash of its answer. The questions are
//! what the elaboration kept, each once in the order first made:
//!
//! - a part of a member of another block a rule read (`Check::take_reads`
//!   and the elaborator's own, `Elaborated::reads`), the rules on a
//!   member among them, and the hash of the part (`hashes.rs`), or for
//!   the rules, of the lemma of each rule in force on it with the hash of
//!   its type;
//! - a name looked up in another module (`Elaborated::names_read`) and
//!   what it stands for there, or that it is private or absent;
//! - what the block asked of the file and the run beside those
//!   (`luminus_elaborator`, `outside.rs`): a name of the file, a path, a
//!   root, a role, a row of the library a rule asked (`luminus_kernel`,
//!   `stated.rs`: a member by the role it is stated in and the member it
//!   names, an instance of a judgment or of `View` at a former, `Content`
//!   and `List`), an instance at a slot the elaborator asked the table
//!   (absent too), the constructors of a `type` as its module holds them,
//!   the C symbol of a declared function, and whether the block of a
//!   shape the block writes is held by an earlier block of the file or a
//!   module below it, which decides whether the block mentions it;
//! - read of the scope as it stands, and so in no list: whether any rule
//!   of computation is in force, and for each block the block imports
//!   whether it has levels, which decides whether a mention of it writes
//!   a site.
//!
//! The answer to each is made by the one function the elaboration asked
//! (`luminus_elaborator::answers`), so whoever verifies a record asks
//! what the block asked. A member an answer names is written as the name
//! another run finds it by (`naming.rs`). A read is of one slot of a
//! table, never of a whole table, so an entry added elsewhere changes no
//! read.
//!
//! Verification reads the questions in the order made and stops at the
//! first whose answer differs, as rustc marks a node green by its reads
//! in order (rustc-dev-guide, "Incremental compilation", The
//! try-mark-green algorithm): any order is sound, since every read must
//! hold, and the order made puts first what decided the later ones.
//!
//! Time: verifying is O(the reads), each a lookup, and a part the hash
//! of its terms, made once in a run for every record that reads it;
//! never the block recorded.

use std::sync::Arc;

use luminus_elaborator::{
    Asked, Elaborated, Found, Instance, Keyed, Names, Program, Row, Stands, answers,
};
use luminus_kernel::Part;
use luminus_terms::{Block, Digest, Judgment, LawKind, Member, RepWord, Stating};

use crate::hashes::Hashes;
use crate::naming::{BlockName, Naming, Scope};
use crate::record::{Outside, Refused};
use crate::words::{In, Out, Unreadable};

/// A question a record asks again, its members by their numbers in the
/// record's table (`Outside`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum Question {
    Part(u32, Part),
    RulesInForce,
    Levels(u32),
    Field {
        module: String,
        name: String,
    },
    /// A name of the file, as the statement at this place among the
    /// statements of the block sees it.
    Name {
        name: String,
        before: u32,
    },
    Path(String),
    Root(String),
    Role(String),
    /// A row of the library a rule asked: a `Stating` by its number
    /// (`statings`) with the member it names, or past them `Content`,
    /// then `List`.
    Row(u32, Option<u32>),
    /// A slot: each key a member of the block in work, or a number.
    Instance([(bool, u32); 2]),
    Constructors(u32),
    Symbol(u32),
    /// Whether the block of a shape is held where the file sees it, the
    /// shape by its number among the blocks.
    Shape(u32),
}

/// Every `Stating`, by its number in a record.
fn statings() -> Vec<Stating> {
    let judgments = [
        Judgment::Objective,
        Judgment::Splits,
        Judgment::Capturable,
        Judgment::NoSize,
        Judgment::Plain,
        Judgment::NoMask,
        Judgment::Depth,
        Judgment::OneValue,
    ];
    let mut all = vec![Stating::Rule];
    all.extend(judgments.map(Stating::Instance));
    all.extend([
        Stating::View,
        Stating::NaturalOf,
        Stating::IntegerOf,
        Stating::FromBits,
    ]);
    all.extend([RepWord::Cells, RepWord::Integer, RepWord::Address].map(Stating::RepWord));
    all.push(Stating::Fraction);
    all.extend(
        [
            LawKind::BottomPositive,
            LawKind::TopPositive,
            LawKind::KeepsRatio,
            LawKind::OneSpelling,
        ]
        .map(Stating::Law),
    );
    all.extend([
        Stating::Packing { packs: false },
        Stating::Packing { packs: true },
        Stating::Layout,
        Stating::Replicate,
    ]);
    all
}

const PARTS: [Part; 6] = [
    Part::Kind,
    Part::Type,
    Part::Body,
    Part::Constructors,
    Part::Acts,
    Part::Rules,
];

/// What answers a read now: the scope, the names of blocks, the hashes
/// of parts, where the statements of the block stand in its file, and
/// each block the record names, found where first asked.
pub(crate) struct Answering<'a, 'r> {
    pub(crate) naming: &'r mut Naming,
    pub(crate) scope: Scope<'a>,
    pub(crate) hashes: &'r mut Hashes,
    pub(crate) statements: &'r [u32],
}

/// A member of another block named by an answer, written as its name.
fn named(
    out: &mut Out,
    naming: &mut Naming,
    scope: Scope<'_>,
    block: &Arc<Block>,
    member: Member,
) -> Option<()> {
    naming.name(block, scope)?.write(out);
    out.word(member.index() as u32);
    Some(())
}

fn stands(
    out: &mut Out,
    naming: &mut Naming,
    scope: Scope<'_>,
    stands: Option<&Stands>,
) -> Option<()> {
    match stands {
        None => out.word(0),
        Some(Stands::Member(block, member)) => {
            out.word(1);
            named(out, naming, scope, block, *member)?;
        }
        Some(Stands::Module(module)) => {
            out.word(2);
            out.text(module.name());
        }
        Some(Stands::Failed(failure)) => {
            out.word(3);
            out.text(&failure.module);
            out.word(failure.statement);
        }
    }
    Some(())
}

impl Answering<'_, '_> {
    /// The hash of the answer to a question now, each member it names
    /// found by `members`; none where a member it names, or names in its
    /// answer, has no name or is not in the run.
    pub(crate) fn answer(
        &mut self,
        question: &Question,
        members: &dyn Fn(u32) -> Option<(Arc<Block>, Member)>,
        blocks: &dyn Fn(u32) -> Option<Arc<Block>>,
    ) -> Option<Digest> {
        let (naming, scope) = (&mut *self.naming, self.scope);
        let (names, program): (&Names, &Program) = (scope.names, scope.program);
        let mut out = Out::default();
        match question {
            Question::Part(member, Part::Rules) => {
                let (block, member) = members(*member)?;
                out.text("rules");
                match names.rules_in_force(program).lemmas_on(&block, member) {
                    None => out.word(0),
                    Some(lemmas) => {
                        out.word(1);
                        out.count(lemmas.len());
                        for (lemma, of, conditional) in lemmas {
                            named(&mut out, naming, scope, lemma, of)?;
                            out.flag(conditional);
                            let lemma = Arc::clone(lemma);
                            let type_ = self.hashes.part(&lemma, of, Part::Type, naming, scope)?;
                            out.0.extend_from_slice(&type_);
                        }
                    }
                }
            }
            Question::Part(member, part) => {
                let (block, member) = members(*member)?;
                return self.hashes.part(&block, member, *part, naming, scope);
            }
            Question::RulesInForce => {
                out.text("rules in force");
                out.flag(names.rules_in_force(program).any());
            }
            Question::Levels(block) => {
                out.text("levels");
                out.flag(blocks(*block)?.has_levels());
            }
            Question::Field { module, name } => {
                out.text("field");
                let module = program.module_named(module)?;
                let (found, held) = module.field(name);
                out.word(match found {
                    Found::Public => 0,
                    Found::Private => 1,
                    Found::Absent => 2,
                });
                stands(&mut out, naming, scope, held)?;
            }
            Question::Name { name, before } => {
                out.text("name");
                let before = crate::key::statement_at(self.statements, *before)?;
                stands(&mut out, naming, scope, answers::name(names, name, before))?;
            }
            Question::Path(path) => {
                out.text("path");
                match answers::path(program, path) {
                    None => out.word(0),
                    Some(luminus_elaborator::Reached::Folder) => out.word(1),
                    Some(luminus_elaborator::Reached::File(file)) => {
                        out.word(2);
                        stands(&mut out, naming, scope, program.module(file))?;
                    }
                }
            }
            Question::Root(name) => {
                out.text("root");
                out.flag(answers::root(program, name));
            }
            Question::Role(role) => {
                out.text("role");
                let role = luminus_elaborator::Role::of_name(role)?;
                match answers::role(names, program, role) {
                    None => out.word(0),
                    Some((block, member)) => {
                        out.word(1);
                        named(&mut out, naming, scope, block, member)?;
                    }
                }
            }
            Question::Row(row, member) => {
                out.text("row");
                let all = statings();
                let member = match member {
                    None => None,
                    Some(number) => Some(members(*number)?),
                };
                let row = match *row as usize {
                    stating if stating < all.len() => Row::Stating(all[stating], member),
                    content if content == all.len() => Row::Content,
                    list if list == all.len() + 1 => Row::List,
                    _ => return None,
                };
                match answers::row(names, program, &row) {
                    None => out.word(0),
                    Some((block, member)) => {
                        out.word(1);
                        named(&mut out, naming, scope, block, member)?;
                    }
                }
            }
            Question::Instance(keys) => {
                out.text("instance");
                // A key of the block in work is of the address zero, which
                // no table of the run holds: the answer is of the other
                // key alone, and of none where both are its own.
                let key = |(own, number): (bool, u32)| -> Option<Option<(usize, Member)>> {
                    if own {
                        return Some(None);
                    }
                    let (block, member) = members(number)?;
                    Some(Some((Arc::as_ptr(&block) as usize, member)))
                };
                let found = match (key(keys[0])?, key(keys[1])?) {
                    (None, None) => Instance::Absent,
                    (Some(trait_), None) => {
                        answers::instance(names, program, (trait_, (0, trait_.1)))
                    }
                    (None, Some(former)) => {
                        answers::instance(names, program, ((0, former.1), former))
                    }
                    (Some(trait_), Some(former)) => {
                        answers::instance(names, program, (trait_, former))
                    }
                };
                match found {
                    Instance::Declared(block, member) => {
                        out.word(1);
                        named(&mut out, naming, scope, block, member)?;
                    }
                    Instance::RestsOn(name, failure) => {
                        out.word(2);
                        out.text(name);
                        out.text(&failure.module);
                        out.word(failure.statement);
                    }
                    Instance::Absent => out.word(0),
                }
            }
            Question::Constructors(member) => {
                out.text("constructors");
                let (block, member) = members(*member)?;
                match answers::constructors(names, program, &block, member) {
                    None => out.word(0),
                    Some(constructors) => {
                        out.word(1);
                        out.count(constructors.len());
                        for constructor in constructors {
                            out.text(constructor.name.as_deref().unwrap_or(""));
                            out.flag(constructor.name.is_some());
                            out.word(constructor.member.index() as u32);
                            out.flag(constructor.public);
                        }
                    }
                }
            }
            Question::Symbol(member) => {
                out.text("symbol");
                let (block, member) = members(*member)?;
                match answers::symbol(names, program, &block, member) {
                    None => out.word(0),
                    Some(symbol) => {
                        out.word(1);
                        out.bytes(symbol);
                    }
                }
            }
            Question::Shape(block) => {
                out.text("shape");
                out.flag(answers::shape(names, &blocks(*block)?).is_some());
            }
        }
        Some(*blake3::hash(&out.0).as_bytes())
    }
}

impl Question {
    /// The read in words, each member it names by its block's name and
    /// its number there, for a failure to name it.
    pub(crate) fn describe(&self, blocks: &[BlockName], members: &[(u32, u32)]) -> String {
        let member = |number: u32| -> String {
            match members.get(number as usize) {
                Some(&(block, member)) => match blocks.get(block as usize) {
                    Some(name) => format!("member {member} of {name}"),
                    None => format!("member {member} of no block"),
                },
                None => "no member".to_owned(),
            }
        };
        match self {
            Self::Part(of, part) => format!("the part {part:?} of {}", member(*of)),
            Self::RulesInForce => self.kind().to_owned(),
            Self::Levels(block) => match blocks.get(*block as usize) {
                Some(name) => format!("whether {name} has levels"),
                None => "whether no block has levels".to_owned(),
            },
            Self::Field { module, name } => format!("the name `{name}` of `{module}`"),
            Self::Name { name, before } => {
                format!("the name `{name}` of the file before statement {before} of the block")
            }
            Self::Path(path) => format!("the path `{path}`"),
            Self::Root(root) => format!("the root `{root}`"),
            Self::Role(role) => format!("the role `{role}`"),
            Self::Row(row, of) => match of {
                Some(of) => format!("row {row} of the library at {}", member(*of)),
                None => format!("row {row} of the library"),
            },
            Self::Instance(keys) => {
                let key = |(own, number): (bool, u32)| {
                    if own {
                        format!("member {number} of the block")
                    } else {
                        member(number)
                    }
                };
                format!("the instance at {} and {}", key(keys[0]), key(keys[1]))
            }
            Self::Constructors(of) => format!("the names of the constructors of {}", member(*of)),
            Self::Symbol(of) => format!("the symbol of {}", member(*of)),
            Self::Shape(block) => match blocks.get(*block as usize) {
                Some(name) => format!("whether {name} is held where the file sees it"),
                None => "whether no shape is held".to_owned(),
            },
        }
    }

    /// The kind of the read, for counting.
    pub(crate) fn kind(&self) -> &'static str {
        match self {
            Self::Part(_, part) => match part {
                Part::Kind => "the kind of a member",
                Part::Type => "a type",
                Part::Body => "a body",
                Part::Constructors => "constructors",
                Part::Acts => "whether it acts",
                Part::Rules => "the rules on a member",
            },
            Self::RulesInForce => "whether rules are in force",
            Self::Levels(_) => "whether a block has levels",
            Self::Field { .. } => "a name of another module",
            Self::Name { .. } => "a name of the file",
            Self::Path(_) => "a path",
            Self::Root(_) => "a root",
            Self::Role(_) => "a role",
            Self::Row(..) => "a row of the library",
            Self::Instance(_) => "an instance",
            Self::Constructors(_) => "the names of constructors",
            Self::Symbol(_) => "a symbol",
            Self::Shape(_) => "whether a shape is held",
        }
    }

    pub(crate) fn write(&self, out: &mut Out) {
        match self {
            Self::Part(member, part) => {
                out.word(0);
                out.word(*member);
                out.word(PARTS.iter().position(|of| of == part).unwrap_or(0) as u32);
            }
            Self::RulesInForce => out.word(1),
            Self::Levels(block) => {
                out.word(2);
                out.word(*block);
            }
            Self::Field { module, name } => {
                out.word(3);
                out.text(module);
                out.text(name);
            }
            Self::Name { name, before } => {
                out.word(4);
                out.text(name);
                out.word(*before);
            }
            Self::Path(path) => {
                out.word(5);
                out.text(path);
            }
            Self::Root(name) => {
                out.word(6);
                out.text(name);
            }
            Self::Role(role) => {
                out.word(7);
                out.text(role);
            }
            Self::Row(row, member) => {
                out.word(8);
                out.word(*row);
                out.word(member.map_or(0, |member| member + 1));
            }
            Self::Instance(keys) => {
                out.word(9);
                for (own, number) in keys {
                    out.flag(*own);
                    out.word(*number);
                }
            }
            Self::Constructors(member) => {
                out.word(10);
                out.word(*member);
            }
            Self::Symbol(member) => {
                out.word(11);
                out.word(*member);
            }
            Self::Shape(block) => {
                out.word(12);
                out.word(*block);
            }
        }
    }

    pub(crate) fn read(from: &mut In<'_>) -> Result<Self, Unreadable> {
        Ok(match from.word()? {
            0 => {
                let member = from.word()?;
                let part = *PARTS.get(from.word()? as usize).ok_or(Unreadable)?;
                Self::Part(member, part)
            }
            1 => Self::RulesInForce,
            2 => Self::Levels(from.word()?),
            3 => Self::Field {
                module: from.text()?.to_owned(),
                name: from.text()?.to_owned(),
            },
            4 => Self::Name {
                name: from.text()?.to_owned(),
                before: from.word()?,
            },
            5 => Self::Path(from.text()?.to_owned()),
            6 => Self::Root(from.text()?.to_owned()),
            7 => Self::Role(from.text()?.to_owned()),
            8 => {
                let row = from.word()?;
                let member = from.word()?.checked_sub(1);
                Self::Row(row, member)
            }
            9 => {
                let mut keys = [(false, 0); 2];
                for key in &mut keys {
                    *key = (from.flag()?, from.word()?);
                }
                Self::Instance(keys)
            }
            10 => Self::Constructors(from.word()?),
            11 => Self::Symbol(from.word()?),
            12 => Self::Shape(from.word()?),
            _ => return Err(Unreadable),
        })
    }
}

/// The questions of a block's elaboration, in the order they are
/// verified: the names first, which decided what the rest read, then
/// what it asked of the run, then the parts read; and the reads of the
/// scope.
///
/// # Errors
///
/// Where a member it names has no name (`Refused::Unnamed`).
pub(crate) fn questions(
    elaborated: &Elaborated,
    keyed: &crate::key::Keyed,
    naming: &mut Naming,
    scope: Scope<'_>,
    outside: &mut Outside,
) -> Result<Vec<Question>, Refused> {
    let mut questions = Vec::new();
    for read in &elaborated.names_read {
        questions.push(Question::Field {
            module: read.module.name().to_owned(),
            name: read.name.clone(),
        });
    }
    let all = statings();
    for asked in &elaborated.asked {
        let mut member =
            |block: &Arc<Block>, member: Member| outside.member(block, member, naming, scope);
        questions.push(match asked {
            Asked::Name { name, before } => Question::Name {
                name: name.clone(),
                before: keyed.place_of(*before).ok_or(Refused::Elsewhere)?,
            },
            Asked::Path(path) => Question::Path(path.clone()),
            Asked::Root(name) => Question::Root(name.clone()),
            Asked::Role(role) => Question::Role(role.name().to_owned()),
            Asked::Row(Row::Stating(stating, named)) => {
                let number = all
                    .iter()
                    .position(|of| of == stating)
                    .ok_or(Refused::Unnamed)?;
                Question::Row(
                    number as u32,
                    named.as_ref().map(|(block, of)| member(block, *of)),
                )
            }
            Asked::Row(Row::Content) => Question::Row(all.len() as u32, None),
            Asked::Row(Row::List) => Question::Row(all.len() as u32 + 1, None),
            Asked::Instance(trait_, former) => {
                let mut key = |(block, of): &Keyed| match block {
                    None => (true, of.index() as u32),
                    Some(block) => (false, member(block, *of)),
                };
                Question::Instance([key(trait_), key(former)])
            }
            Asked::Constructors(block, of) => Question::Constructors(member(block, *of)),
            Asked::Symbol(block, of) => Question::Symbol(member(block, *of)),
            Asked::Shape(block) => Question::Shape(outside.block(block, naming, scope)),
        });
    }
    questions.push(Question::RulesInForce);
    // An elaboration that kept no reads has no record: it would hold
    // wherever its block is.
    let Some(reads) = &elaborated.reads else {
        return Err(Refused::Unread);
    };
    for read in reads {
        let number = outside.member(&read.block, read.member, naming, scope);
        questions.push(Question::Part(number, read.part));
    }
    if let Some(block) = elaborated.block() {
        let mut asked = luminus_structures::Set::default();
        for imported in block.imports() {
            let number = outside.block(imported, naming, scope);
            if asked.insert(number) {
                questions.push(Question::Levels(number));
            }
        }
    }
    if outside.unnamed {
        return Err(Refused::Unnamed);
    }
    Ok(questions)
}
