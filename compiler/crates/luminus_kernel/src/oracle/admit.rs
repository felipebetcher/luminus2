//! The admission of a finished block.
//!
//! The kernel is shown a frozen block and answers whether it stands. It
//! checks the declared type of each member in their order, each reading
//! only the members before it, then each body against its type. A block
//! it admits comes back as an `Admitted`, which nothing else makes: what
//! reads only checked definitions takes an `Admitted`.
//!
//! Time: the typing of the terms of the block, and O(1) for each import to
//! see that its block was admitted. Nothing costs in how many blocks were
//! admitted before. Space: the region of the check, which the next
//! admission uses again, and one entry for each block admitted.
//!
//! After each member the log of its classes and of its count of uses is
//! replayed (`count.rs`), and the member stands only where nothing is
//! refused: the kernel counts by the rule an elaborator counted by, and
//! takes no count on trust.
//!
//! Whether each definition is an action is stated in the block, and is
//! checked against the reasons the typing of its body found
//! (`action.rs`): O(the reasons) for each member.
//!
//! Each fact about levels the typing asks is kept as it is asked
//! (`facts.rs`), and is what the block states once it is typed. Whoever
//! proposes the block hands in who finds the ranks that show the facts
//! stand together, and the ranks are checked against them when the walk
//! ends (`level.rs`, `check_table`): O(depth) lookups for each fact.
//!
//! The rules of computation the check reads are stated in the block,
//! each as a mention of its lemma (`computation.rs`): the kernel reads
//! those and no other, so what it answers depends on the block and on
//! the blocks it mentions alone.
//!
//! How each definition ends is stated in the block, with where each
//! member was written on the clock of the block (`termination.rs`). A
//! type is checked at the position it was written at and a body at its
//! own: a mention reads only a member declared by then, and a definition
//! of the block unfolds only where its cycle of calls was whole before.
//! Each mention a body makes of a definition whose cycle was not whole
//! is then checked against the lists: O(the shorter list) for each.
//! Positivity reads every body, at the end of the clock. No answer is
//! kept from one position to another: the kernel takes the types, then
//! the bodies, so its positions go back, and an answer may hold a value
//! opened where more unfolds.

use std::sync::{Arc, Mutex};

use luminus_terms::{
    Block, Class, Declaration, Form, Known, Member, Read, Shape, Site, Stating, Target, Term,
};

use crate::rules::check::Check;
use crate::rules::class::{Answer, Held};
use crate::rules::count::{FaultKind, Obligation};
use crate::rules::facts::LevelsKept;
use crate::rules::level::check_table;
use crate::rules::rules_in_force::{Rule, Rules, Symbol};
use crate::rules::run::{Limits, Refusal, Wrong};
use crate::rules::stated::{RowsInForce, StatedRow};
use crate::rules::typed::{Expected, Typed};
use crate::rules::value::{Environment, Global, Value};
use luminus_structures::Map;

impl<'s> Check<'s> {
    /// The rule of a type a declaration writes: it stands where nothing
    /// is counted, and it is a type. Its first step: the erased position
    /// is entered, and the driver walks the type there and keeps it
    /// (`DeclaringType::answer`).
    pub fn declared_type(&mut self) -> DeclaringType {
        self.enter_erased();
        DeclaringType { entered: () }
    }

    /// What the class of its type asks of a declared member or of a
    /// definition (`language/syntax.md`, Definitions): a declared type
    /// writes its class, and no value used once stands at the top level,
    /// where nothing could use it once, nor a declared value in the
    /// program that is no address. A declared value of class `ghost` is
    /// assumed as every declaration is, of `Empty` too.
    /// `mark` is the mark a declaration writes before its type: it fits
    /// the type as on a binder, and the class is the one the name then
    /// holds the value at.
    ///
    /// The answer says what the declaration is, which is where its
    /// attributes may stand (`language/syntax.md`, Attributes).
    ///
    /// # Errors
    ///
    /// `BareType`, `DeclaredValueNothingGives`, and what `class_of`
    /// refuses.
    pub fn declared_class(
        &mut self,
        type_: Value,
        external: bool,
        mark: Option<Class>,
    ) -> Result<Declared, Refusal> {
        if let Some(mark) = mark {
            self.oblige(crate::rules::count::Obligation::Fits { mark, type_ })?;
        }
        let mut result = self.weak_head(type_)?;
        let mut kind = None;
        let mut binders = Vec::new();
        if matches!(result, Value::FunctionType(_)) {
            let mut telescope = self.telescope(result)?;
            kind = Some(self.telescope_kind(&telescope)?);
            let names = self
                .signature(&telescope)?
                .into_iter()
                .map(|sign| sign.name);
            // Only tracked functions pass on the token of an invariant that
            // is open (`language/concurrency.md`, Invariants): a binder in
            // the program of one that runs, and its result, hold none.
            let runs = kind == Some(luminus_terms::Kind::Runs);
            for name in names {
                let binder = self.next_binder(&telescope)?;
                let parameter = self.parameter(&telescope)?;
                let sort = matches!(self.weak_head(parameter)?, Value::Sort(..));
                binders.push((name, sort));
                if runs && !binder.constant {
                    self.oblige(Obligation::NoOpened {
                        mark: binder.mark,
                        type_: parameter,
                    })?;
                }
                self.bind(&mut telescope)?;
            }
            let under = self.result(&telescope)?;
            if runs {
                self.oblige(Obligation::NoOpened {
                    mark: None,
                    type_: under,
                })?;
            }
            result = self.weak_head(under)?;
        }
        if let Value::Sort(class, _) = result {
            return match class {
                None if external => Err(Wrong::Fault(FaultKind::BareType).into()),
                _ => Ok(Declared::Sort { class, binders }),
            };
        }
        if let Some(kind) = kind {
            return Ok(Declared::Function(kind));
        }
        let nothing_gives = match mark {
            Some(mark) => self.held(Some(mark), type_, Held::Linear)?.once(),
            None => self.class_of(type_)?.used_once != Answer::No,
        };
        // A declared value in the program is an address the linker
        // gives; of any other `free` type, each mention would be a
        // hidden load.
        let in_program = match mark {
            Some(Class::Ghost | Class::Tracked) => false,
            _ => {
                let class = self.class_of(type_)?;
                class.in_program == crate::rules::class::Answer::Yes
                    && class.used_once == crate::rules::class::Answer::No
            }
        };
        let address = matches!(
            self.known_head(type_)?,
            Some(luminus_terms::Known::Former {
                table: Some(luminus_terms::Table::Address),
                ..
            })
        );
        if nothing_gives || (external && in_program && !address) {
            return Err(Wrong::Fault(FaultKind::DeclaredValueNothingGives).into());
        }
        Ok(Declared::Value)
    }

    /// Checks that a `type` that states a class may have it: one written
    /// `free` has no field used once
    /// (`language/syntax.md`, Inductive types). It is asked once every
    /// constructor of the type is declared.
    ///
    /// # Errors
    ///
    /// `MarkDoesNotFit`, and what `class_of` refuses.
    pub fn stated_class_fits(&mut self, former: Member) -> Result<(), Refusal> {
        let Some(Declaration::Former { type_, .. }) = self.work.declaration(former) else {
            return Ok(());
        };
        let type_ = self.evaluate(type_, Environment::EMPTY)?;
        let mut telescope = None;
        let mut result = self.weak_head(type_)?;
        if let Value::FunctionType(_) = result {
            let mut binders = self.telescope(result)?;
            while binders.given() < binders.count() {
                self.bind(&mut binders)?;
            }
            let under = self.result(&binders)?;
            result = self.weak_head(under)?;
            telescope = Some(binders);
        }
        if !matches!(result, Value::Sort(Some(Class::Free), _)) {
            return Ok(());
        }
        let root = self.state.root;
        let global = self.state.resolve(&self.work, root, Target::Own(former));
        if self.fields_used_once(global, telescope.as_ref())? {
            return Err(Wrong::Fault(FaultKind::MarkDoesNotFit).into());
        }
        Ok(())
    }

    /// The rule of the body of a definition: it is walked at the type the
    /// member declares, where nothing runs. Its first step: the position
    /// of the value is entered, and the driver walks the body there at the
    /// type it asks (`DefiningBody::answer`).
    ///
    /// # Errors
    ///
    /// `Undeclared`.
    pub fn body_of(&mut self, member: Member) -> Result<DefiningBody, Refusal> {
        let type_ = match self.work.declaration(member) {
            Some(Declaration::Declared { type_ } | Declaration::Definition { type_, .. }) => type_,
            _ => return Err(Wrong::Undeclared.into()),
        };
        let expected = self.evaluate(type_, Environment::EMPTY)?;
        let begun = self.definition_begins(expected);
        Ok(DefiningBody { expected, begun })
    }

    /// Whether a definition of a type is an action by that type alone: it
    /// is a function type that takes or gives a value used once (rule 6
    /// of Rules). O(the binders).
    ///
    /// # Errors
    ///
    /// What the classes of the binders refuse.
    pub fn acts_by_type(&mut self, type_: Value) -> Result<bool, Refusal> {
        match self.weak_head(type_)? {
            Value::FunctionType(_) => self.takes_or_gives_used_once(type_),
            _ => Ok(false),
        }
    }

    /// Declares a former of a block being written, of a type a rule
    /// typed, with `parameters` parameters and the bytes of the tag an
    /// attribute fixes, by the rule of a former.
    ///
    /// # Errors
    ///
    /// What the rule of a former refuses.
    pub fn declare_former(
        &mut self,
        member: Member,
        type_: &Typed,
        parameters: u32,
        tag: Option<luminus_terms::TagWidth>,
    ) -> Result<(), Refusal> {
        self.writer_mut().former(member, type_, parameters, tag);
        self.former(type_.term, parameters)
    }

    /// Declares a constructor of a former of a block being written, of a
    /// type a rule typed, by the rule of a constructor.
    ///
    /// # Errors
    ///
    /// What the rule of a constructor refuses.
    pub fn declare_constructor(
        &mut self,
        member: Member,
        former: Member,
        type_: &Typed,
    ) -> Result<(), Refusal> {
        self.writer_mut().constructor(member, former, type_);
        let levels = self
            .field_levels
            .get(&type_.term)
            .cloned()
            .unwrap_or_default();
        self.constructor(type_.term, former, &levels)
    }

    /// The rule of a former: its type ends in a sort, under binders of
    /// which the first `parameters` are its parameters.
    fn former(&mut self, type_: Term, parameters: u32) -> Result<(), Refusal> {
        let type_ = self.evaluate(type_, Environment::EMPTY)?;
        let result = match self.weak_head(type_)? {
            Value::FunctionType(_) => {
                let mut telescope = self.telescope(type_)?;
                if telescope.count() < parameters {
                    return Err(Wrong::FormerType.into());
                }
                while telescope.given() < telescope.count() {
                    self.bind(&mut telescope)?;
                }
                self.result(&telescope)?
            }
            other if parameters == 0 => other,
            _ => return Err(Wrong::FormerType.into()),
        };
        match self.weak_head(result)? {
            Value::Sort(_, level) => {
                if let Some(level) = self.one_level(level) {
                    self.sort_definable(level);
                }
                Ok(())
            }
            other => Err(self.refuse(other, Wrong::FormerType)),
        }
    }

    /// The rule of a constructor: its first binders are the parameters
    /// of its former, of the same types; the rest are its fields; and
    /// its result is the former at those parameters, as variables, and
    /// at an index for each binder the former has beyond them. `levels`
    /// holds the level of the sort of each of its binders: the `type` is
    /// at least at the level of every field, its parameters not counting.
    fn constructor(
        &mut self,
        type_: Term,
        former: Member,
        levels: &[crate::rules::level::Found],
    ) -> Result<(), Refusal> {
        let root = self.state.root;
        let former = self.state.resolve(&self.work, root, Target::Own(former));
        let stated = self.state.parameters(&self.work, former)?;
        let former_type = self.state.type_by_rule(&self.work, former)?;
        let type_ = self.evaluate(type_, Environment::EMPTY)?;
        let mut parameters = Vec::new();
        let mut of_former = match self.weak_head(former_type)? {
            Value::FunctionType(_) => Some(self.telescope(former_type)?),
            _ => None,
        };
        let result = match self.weak_head(type_)? {
            Value::FunctionType(_) => {
                let mut own = self.telescope(type_)?;
                if own.count() < stated {
                    return Err(Wrong::ConstructorResult.into());
                }
                for _ in 0..stated {
                    let of_former = of_former.as_mut().ok_or(Wrong::ConstructorResult)?;
                    let expected = self.parameter(of_former)?;
                    let found = self.parameter(&own)?;
                    // Of the same type, at the same levels: a field that
                    // reads a parameter stands at the level the former's
                    // parameter has, so the `type` is at least there.
                    self.fits_alone(found, expected)?;
                    self.fits_alone(expected, found)?;
                    let variable = self.bind(&mut own)?;
                    self.give(of_former, variable)?;
                    parameters.push(variable);
                }
                while own.given() < own.count() {
                    self.bind(&mut own)?;
                }
                self.result(&own)?
            }
            other if stated == 0 => other,
            _ => return Err(Wrong::ConstructorResult.into()),
        };
        let binders = of_former.as_ref().map_or(0, |of_former| of_former.count());
        if !self.is_former_at(result, former, &parameters, binders)? {
            return Err(Wrong::ConstructorResult.into());
        }
        let sort = match &mut of_former {
            Some(of_former) => {
                while of_former.given() < of_former.count() {
                    self.bind(of_former)?;
                }
                self.result(of_former)?
            }
            None => former_type,
        };
        let Value::Sort(_, sort) = self.weak_head(sort)? else {
            return Err(Wrong::FormerType.into());
        };
        let fields = levels.get(parameters.len()..).unwrap_or(&[]);
        self.fields_at_most(fields, sort)
    }

    /// Whether a type is a former at exactly these variables for its
    /// parameters, and at `binders` arguments in all.
    fn is_former_at(
        &mut self,
        type_: Value,
        former: Global,
        parameters: &[Value],
        binders: u32,
    ) -> Result<bool, Wrong> {
        let Value::Rigid(rigid) = self.weak_head(type_)? else {
            return Ok(false);
        };
        let rigid = self.state.region.rigids[rigid.0];
        let (start, count) = rigid
            .arguments
            .map_or((0, 0), |given| (given.start, given.count));
        if !self.state.same_global(rigid.global(), former) || count != binders {
            return Ok(false);
        }
        for (position, parameter) in parameters.iter().enumerate() {
            let argument = self.state.region.value(start + position as u32);
            let argument = argument.ok_or(Wrong::Malformed)?;
            if self.state.force(&self.work, argument)? != *parameter {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// What a block states it reads beside what its terms mention: the
/// rules of computation, and the mention of each member stated, by the
/// role it is stated in and the member it names (`Known::stating`), the
/// lemma of a rule naming itself.
pub(crate) struct Stated {
    rules: Rules,
    mentions: crate::rules::known::StatedReads,
}

impl Stated {
    /// Reads the rules a block states. Each is the mention of a member
    /// of another block, which the kernel admitted before this one, so
    /// no rule is read inside the block of its own lemma and no proof
    /// rests on the rule it proves. O(the left sides of the rules).
    ///
    /// # Errors
    ///
    /// `NoRule` where a mention stated is of a member of the block, or
    /// of one that states no rule and is stated no role a rule asks for.
    pub(crate) fn of(block: &Block) -> Result<Self, Wrong> {
        let mut stated = Self {
            rules: Rules::new(),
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
            stated.rules = stated.rules.with(Arc::new(rule));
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

/// A block the kernel admitted. Only `Kernel::admit` makes one.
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

/// Why the kernel does not admit a block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused {
    /// The member that does not stand; none where the block itself does
    /// not.
    pub member: Option<Member>,
    pub reason: Wrong,
}

/// What the kernel answers of a block it is shown.
pub struct Shown {
    /// The block, shared from here on. It states what the walk kept of
    /// its levels: all of it where it is admitted, and what was kept
    /// until the refusal otherwise, so that whoever goes on to the
    /// blocks after it reads it as far as it stands.
    pub block: Arc<Block>,
    pub admitted: Result<Admitted, Refused>,
    /// Where the reason is `Level`: the site of the block that the fact
    /// which cannot stand names.
    pub blamed: Option<Site>,
}

/// The blocks a kernel and those beside it admitted, frozen: shared by
/// `Arc` with no lock, and read beneath the set of a later run
/// (`Kernel::over`).
#[derive(Clone, Default)]
pub struct AdmittedBlocks {
    blocks: Arc<Map<usize, Arc<Block>>>,
    shapes: Arc<Shapes>,
}

/// The block of each shape admitted (`Kernel::admit_shape`), by its
/// shape and what its proposer adds to the key.
type Shapes = Map<(Shape, Vec<u8>), Arc<Block>>;

impl AdmittedBlocks {
    /// Whether these are the blocks of another value: one freeze. O(1).
    #[must_use]
    pub fn same(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.blocks, &other.blocks)
    }
}

pub struct Kernel {
    /// The blocks admitted, by their address, which each entry keeps
    /// alive and so its own. Every kernel of a run shares them.
    admitted: Arc<Mutex<Map<usize, Arc<Block>>>>,
    /// The block of each shape admitted in the run, shared as the blocks
    /// are.
    shapes: Arc<Mutex<Shapes>>,
    /// The blocks admitted before the run, read beneath its own.
    beneath: AdmittedBlocks,
    limits: Limits,
}

impl Kernel {
    #[must_use]
    pub fn new(limits: Limits) -> Self {
        Self::over(&AdmittedBlocks::default(), limits)
    }

    /// A kernel that admits into a set of its own and reads the blocks
    /// given as admitted beneath it: a run over what an earlier run
    /// admitted, whose own blocks go with it.
    #[must_use]
    pub fn over(beneath: &AdmittedBlocks, limits: Limits) -> Self {
        Self {
            admitted: Arc::default(),
            shapes: Arc::default(),
            beneath: beneath.clone(),
            limits,
        }
    }

    /// A kernel for another thread of the run: it admits into the same
    /// set of blocks.
    #[must_use]
    pub fn beside(&self) -> Self {
        Self {
            admitted: Arc::clone(&self.admitted),
            shapes: Arc::clone(&self.shapes),
            beneath: self.beneath.clone(),
            limits: self.limits,
        }
    }

    /// What this kernel, those beside it and the blocks beneath them
    /// admitted, frozen. O(the blocks).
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

    /// The blocks this kernel reads beneath its own.
    #[must_use]
    pub fn beneath(&self) -> &AdmittedBlocks {
        &self.beneath
    }

    /// The bounds each check of this kernel runs within.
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

impl Default for Kernel {
    fn default() -> Self {
        Self::new(Limits::default())
    }
}

/// What a declaration or a definition is by its type: what
/// `Check::declared_class` answers.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Declared {
    /// A type or a former, of the class its sort writes; for a former,
    /// each of its binders in order, its name and whether it is of a
    /// sort.
    Sort {
        class: Option<Class>,
        binders: Vec<(Option<String>, bool)>,
    },
    /// A function of the kind its type gives, whose result is no sort.
    Function(luminus_terms::Kind),
    /// Any other value.
    Value,
}

/// The first step of the rule of a type a declaration writes
/// (`Check::declared_type`): the erased position is entered.
#[must_use]
pub struct DeclaringType {
    entered: (),
}

impl DeclaringType {
    /// The type, walked in the position entered: it is a type, taken
    /// there, and handed back for the driver to keep.
    ///
    /// # Errors
    ///
    /// `NotAType`, and the unknown its type waits on.
    pub fn answer<'s>(self, check: &mut Check<'s>, type_: Typed) -> Result<Typed, Refusal> {
        let Self { entered: () } = self;
        check.take(&type_)?;
        check.leave();
        check.is_sort(type_.type_())?;
        Ok(type_)
    }
}

/// The first step of the rule of the body of a definition
/// (`Check::body_of`): the position of its value is entered.
#[must_use]
pub struct DefiningBody {
    expected: Value,
    begun: crate::rules::count::DefinitionBegun,
}

impl DefiningBody {
    /// The type the body is asked at: the one the member declares.
    #[must_use]
    pub fn expected(&self) -> Expected {
        Expected::of(self.expected)
    }

    /// The body, walked at the type asked: taken in the position of the
    /// value, and computed where the definition is of class `free`.
    ///
    /// # Errors
    ///
    /// `Misplaced`.
    pub fn answer<'s>(self, check: &mut Check<'s>, body: Typed) -> Result<Typed, Refusal> {
        check.definition_ends(self.begun, &body)?;
        Ok(body)
    }
}
