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
    Block, Class, Declaration, Form, Known, Member, Read, Shape, Site, Stating, Tag, Target, Term,
};

use crate::rules::action::Reason;
use crate::rules::check::Check;
use crate::rules::class::{Answer, Held};
use crate::rules::count::{FaultKind, Obligation};
use crate::rules::facts::{Keeping, Ranks};
use crate::rules::level::check_table;
use crate::rules::rules_in_force::{InForce, Rule, Rules, Symbol};
use crate::rules::run::{Limits, Refusal, Wrong};
use crate::rules::stated::{RowsInForce, StatedRow, StatedRows};
use crate::rules::termination::AwaitedSignature;
use crate::rules::tries::{Tried, Trying};
use crate::rules::typed::Typed;
use crate::rules::typed::{Expected, Frozen};
use crate::rules::value::{Environment, Global, Region, Value};
use luminus_structures::Map;

impl<'s> Check<'s> {
    /// Checks the declared type of a member of the block in work: it is a
    /// type; that of a former ends in a sort; that of a constructor ends
    /// in its former at the constructor's own leading binders, whose types
    /// are those of the former's.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub(crate) fn declare(&mut self, member: Member) -> Result<(), Refusal> {
        let declaration = self.work.declaration(member).ok_or(Wrong::Undeclared)?;
        let type_ = declaration.type_();
        // The declared type of a definition is walked with its member in
        // work: a mention there of a member of its own cycle is one of its
        // own, read against the binders of the type (`termination.rs`).
        let own = matches!(
            declaration,
            Declaration::Definition { .. } | Declaration::Declared { .. }
        );
        let signature = match own {
            true => {
                self.caller_begins(member);
                match self.work.tag(type_) == Tag::FunctionType {
                    true => Some(self.signature_first()),
                    false => None,
                }
            }
            false => None,
        };
        let declared = self.declare_typed(member, declaration, type_, signature);
        if own {
            self.caller_ends();
        }
        declared
    }

    fn declare_typed(
        &mut self,
        member: Member,
        declaration: Declaration,
        type_: Term,
        signature: Option<AwaitedSignature>,
    ) -> Result<(), Refusal> {
        self.enter_erased();
        // The kind of the type of a constructor says nothing: building a
        // value is no call, and the class of its type is not known until
        // every constructor is declared.
        let typed = match (declaration, self.work.tag(type_)) {
            (Declaration::Constructor { former, .. }, Tag::FunctionType) => {
                // Its first binders are the parameters of its former.
                let parameters = match self.work.declaration(former) {
                    Some(Declaration::Former { parameters, .. }) => parameters as usize,
                    _ => return Err(Wrong::Malformed.into()),
                };
                self.infer_function_type_levels(type_, Environment::EMPTY, Some(parameters), None)
                    .and_then(|(typed, levels)| self.is_sort(typed.type_()).map(|_| levels))
            }
            _ => {
                self.leave();
                let declaring = self.declared_type();
                let walked = match signature {
                    Some(signature) => {
                        self.infer_signature(type_, Environment::EMPTY, signature)?
                    }
                    None => self.infer(type_, Environment::EMPTY)?,
                };
                drop(declaring.answer(self, walked)?);
                self.enter_erased();
                Ok(Vec::new())
            }
        };
        self.leave();
        let levels = typed?;
        if self.work.gives_proof(member) {
            let type_ = self.evaluate(type_, Environment::EMPTY)?;
            if !self.class_of(type_)?.proposition {
                return Err(Wrong::ProofNotShown.into());
            }
        }
        match declaration {
            Declaration::Former {
                type_, parameters, ..
            } => self.former(type_, parameters),
            Declaration::Constructor { type_, former, .. } => {
                self.constructor(type_, former, &levels)
            }
            Declaration::External {
                type_,
                mark,
                variadic,
                polarities,
                depth,
            } => {
                let type_ = self.evaluate(type_, Environment::EMPTY)?;
                // `...` stands in the binders of a function type that runs.
                if let Some(before) = variadic {
                    let Value::FunctionType(closure) = self.weak_head(type_)? else {
                        return Err(Wrong::Malformed.into());
                    };
                    let telescope = self.telescope_of(closure)?;
                    if telescope.kind() != Some(luminus_terms::Kind::Runs)
                        || before > telescope.count()
                    {
                        return Err(Wrong::Malformed.into());
                    }
                }
                let declared = self.declared_class(type_, true, mark)?;
                // A polarity is stated only of a binder of a sort, of a
                // declaration that gives a sort.
                let binders = match &declared {
                    Declared::Sort { binders, .. } => binders.as_slice(),
                    _ => &[],
                };
                for position in 0..luminus_terms::Polarities::BINDERS {
                    let of_a_sort = binders
                        .get(position as usize)
                        .is_some_and(|(_, sort)| *sort);
                    if polarities.of(position) != luminus_terms::Polarity::Mixed && !of_a_sort {
                        return Err(Wrong::Malformed.into());
                    }
                }
                // The binder of its depth is one, of the `Natural` or of a
                // bound of a mask (`judgment.rs`, `depth_binder`).
                if let Some(position) = depth {
                    if usize::from(position) >= binders.len() {
                        return Err(Wrong::Malformed.into());
                    }
                    self.depth_binder(type_, &[], position)?;
                }
                Ok(())
            }
            Declaration::Definition { type_, .. } => {
                let type_ = self.evaluate(type_, Environment::EMPTY)?;
                self.declared_class(type_, false, None).map(|_| ())
            }
            Declaration::Declared { .. } => Ok(()),
        }
    }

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

    /// Checks the body of a member of the block in work against its
    /// declared type, where it has a body.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub(crate) fn define(&mut self, member: Member) -> Result<(), Refusal> {
        let declaration = self.work.declaration(member).ok_or(Wrong::Undeclared)?;
        let Declaration::Definition { body, .. } = declaration else {
            return Ok(());
        };
        // A body that is a function is the one whose binders are the
        // parameters its calls are read against.
        let awaited = match self.work.tag(body) == Tag::Function {
            true => Some(self.function_caller_begins(member)),
            false => {
                self.caller_begins(member);
                None
            }
        };
        let checked = self.body_of(member).and_then(|defining| {
            let expected = defining.expected();
            if self.acts_by_type(expected.type_())? {
                self.own_reason();
            }
            let walked = match awaited {
                Some(awaited) => {
                    self.check_body(body, Environment::EMPTY, expected.type_(), awaited)?
                }
                None => self.check(body, Environment::EMPTY, expected.type_())?,
            };
            defining.answer(self, walked)
        });
        self.caller_ends();
        checked.map(|_| ())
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

/// The rows a block the kernel admitted read, each with the member that
/// answered it: the members it states it read in a role. Admitted, it
/// states exactly what the rows of its scope answered for every row
/// its rules asked (`Kernel::admit`), so a copy of it is shown again
/// with these and no scope. O(the mentions it states).
#[must_use]
pub fn rows_stated(block: &Block) -> StatedRows {
    let mut rows = StatedRows::default();
    for &mention in block.rules() {
        if let Some((lemma, member)) = stated_member(block, mention)
            && let Some((stating, named)) = role_of(lemma, member)
        {
            rows.insert(
                StatedRow::Stating(stating, named),
                (Arc::clone(lemma), member),
            );
        }
    }
    rows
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
    /// Every block, in no order. O(the blocks).
    #[must_use]
    pub fn blocks(&self) -> Vec<Arc<Block>> {
        self.blocks.values().cloned().collect()
    }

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
    region: Region,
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
            region: Region::new(),
            limits,
        }
    }

    /// A kernel for another thread of the run: it admits into the same
    /// set of blocks, with a region of its own.
    #[must_use]
    pub fn beside(&self) -> Self {
        self.beside_within(self.limits)
    }

    /// A kernel that admits into the same set of blocks, within other
    /// bounds or with another tuning.
    #[must_use]
    pub fn beside_within(&self, limits: Limits) -> Self {
        Self {
            admitted: Arc::clone(&self.admitted),
            shapes: Arc::clone(&self.shapes),
            beneath: self.beneath.clone(),
            region: Region::new(),
            limits,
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

    /// Whether a block is admitted, by this kernel, those beside it or
    /// beneath. O(1).
    #[must_use]
    pub fn admits(&self, block: &Arc<Block>) -> bool {
        let key = Arc::as_ptr(block) as usize;
        self.beneath.blocks.contains_key(&key)
            || self
                .admitted
                .lock()
                .expect("no admission panics")
                .contains_key(&key)
    }

    /// Every block admitted by this kernel and those beside it, in no
    /// order, and none of those beneath. O(the blocks).
    #[must_use]
    pub fn admitted(&self) -> Vec<Arc<Block>> {
        let admitted = self.admitted.lock().expect("no admission panics");
        admitted.values().cloned().collect()
    }

    /// Checks a block and admits it, in one walk of its terms. The
    /// block is shown before it is shared, with who finds the ranks of
    /// its levels (`facts.rs`): the walk keeps each fact about levels
    /// its rules ask, the block states them, and the ranks given are
    /// checked against them. Nothing stands between the walk and the
    /// check: a block is admitted here or not at all.
    ///
    /// `rows` are the members of the library the scope of the block
    /// answers rows with (`stated.rs`): the same its elaboration was
    /// given. A rule that asks a row reads the member there whatever the
    /// block states, and the block may state no other member and none
    /// where no member answers (`NotStatedAsRead`).
    ///
    /// Time: the typing of the terms, what the ranks cost, and O(depth)
    /// lookups for each fact kept.
    pub fn admit(
        &mut self,
        block: Block,
        rows: RowsInForce<'_>,
        ranks: impl Ranks + 'static,
    ) -> Shown {
        self.admit_reading(block, rows, ranks, &[]).0
    }

    /// Admits a block its elaboration checked: every block it imports is
    /// admitted, it states what the check kept of its levels, `sites`
    /// giving for each site it was written with the site it has, and the
    /// ranks stand with every fact. It is admitted from here on. Nothing
    /// is walked again.
    pub fn admit_elaborated(
        &mut self,
        mut block: Block,
        levels: Option<crate::rules::facts::LevelsKept>,
        sites: &[Option<luminus_terms::Site>],
    ) -> Shown {
        let known = |block: &Arc<Block>| Arc::as_ptr(block) as usize;
        let refused = |reason| Refused {
            member: None,
            reason,
        };
        let frozen_site = |site: luminus_terms::Site| sites.get(site.index()).copied().flatten();
        let all = {
            let admitted = self.admitted.lock().expect("no admission panics");
            block.imports().all(|import| {
                let key = known(import);
                admitted.contains_key(&key) || self.beneath.blocks.contains_key(&key)
            })
        };
        if !all {
            return Shown {
                block: Arc::new(block),
                admitted: Err(refused(Wrong::NotAdmitted)),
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

    /// Debug: admits as `admit_elaborated`, then walks the block as `admit`
    /// does and says where the two tables of levels differ.
    pub fn admit_compared(
        &mut self,
        mut block: Block,
        levels: Option<crate::rules::facts::LevelsKept>,
        sites: &[Option<luminus_terms::Site>],
        rows: RowsInForce<'_>,
        ranks: impl Ranks + 'static,
        name: &str,
    ) -> Shown {
        let summary = |block: &Block| {
            let levels = block.levels();
            let path = |site: Option<luminus_terms::Site>| {
                site.map(|site| {
                    crate::rules::level::sites_of(block, site)
                        .unwrap_or_default()
                        .into_iter()
                        .map(luminus_terms::Site::index)
                        .collect::<Vec<_>>()
                })
            };
            let mut edges: Vec<_> = levels
                .edges()
                .iter()
                .map(|edge| (path(edge.lower), edge.steps, path(edge.upper)))
                .collect();
            edges.sort();
            let mut ranks: Vec<_> = levels
                .ranks()
                .iter()
                .map(|(site, rank)| (path(Some(*site)), *rank))
                .collect();
            ranks.sort();
            let mut links: Vec<_> = levels
                .links()
                .iter()
                .map(|link| {
                    (
                        path(Some(link.from)),
                        path(Some(link.to)),
                        format!("{:?}", link.kind),
                        link.forward,
                    )
                })
                .collect();
            links.sort();
            let mut defined = Vec::new();
            let mut all: Vec<luminus_terms::Site> = sites.iter().flatten().copied().collect();
            all.sort();
            all.dedup();
            for site in all {
                if let Some(atoms) = levels.defined(site) {
                    let mut parts: Vec<_> = atoms
                        .iter()
                        .map(|atom| (path(atom.level), atom.steps))
                        .collect();
                    parts.sort();
                    defined.push((site.index(), parts));
                }
            }
            format!(
                "has {} edges {edges:?} ranks {ranks:?} links {links:?} defined {defined:?}",
                levels.has_levels()
            )
        };
        let frozen_site = |site: luminus_terms::Site| sites.get(site.index()).copied().flatten();
        let mut open = String::from("none");
        if std::env::var("LVALL").is_ok() {
            eprintln!(
                "LVMAP {name} {:?}",
                sites
                    .iter()
                    .map(|site| site.map(luminus_terms::Site::index))
                    .collect::<Vec<_>>()
            );
        }
        if let Some(kept) = levels {
            match kept.recorded {
                Ok(recorded) => {
                    recorded.renumbered(sites).state(&mut block);
                    open = format!("{} table {:?}", summary(&block), check_table(&block));
                }
                Err((reason, site)) => {
                    open = format!("refused {reason:?} at {:?}", site.and_then(frozen_site))
                }
            }
        }
        let shown = self.admit(block, rows, ranks);
        if std::env::var("LVALL").is_ok() {
            eprintln!("LVDONE");
        }
        let closed = format!(
            "{} admitted {:?}",
            summary(&shown.block),
            shown
                .admitted
                .as_ref()
                .map(|_| ())
                .map_err(|refused| refused.reason)
        );
        if !closed.starts_with(open.split(" table ").next().unwrap_or("")) {
            eprintln!("LVCMP {name}\n  open   {open}\n  closed {closed}");
        }
        shown
    }

    /// Admits a block as `admit` does, and tries each pair of a term of
    /// the block and an alternative of it, a term of the block that its
    /// members do not reach, where the walk first reaches the term
    /// (`tries.rs`): what each try answered, in their order. The block
    /// is admitted or refused as it would be with no try.
    ///
    /// Time: what `admit` costs, and for each try the walk of its
    /// alternative until it ends or is refused.
    pub fn admit_trying(
        &mut self,
        block: Block,
        rows: RowsInForce<'_>,
        ranks: impl Ranks + 'static,
        tries: &[(Term, Term)],
    ) -> (Shown, Vec<Tried>) {
        let (shown, answers) = self.admit_reading(block, rows, ranks, tries);
        (
            shown,
            answers.unwrap_or_else(|| vec![Tried::NotWalked; tries.len()]),
        )
    }

    /// The admission, with the tries of its walk: what each answered,
    /// none where the block was refused before its walk.
    fn admit_reading(
        &mut self,
        mut block: Block,
        rows: RowsInForce<'_>,
        ranks: impl Ranks + 'static,
        tries: &[(Term, Term)],
    ) -> (Shown, Option<Vec<Tried>>) {
        let refused = |reason| Refused {
            member: None,
            reason,
        };
        let known = |block: &Arc<Block>| Arc::as_ptr(block) as usize;
        let admitted = self.admitted.lock().expect("no admission panics");
        let all = block.imports().all(|import| {
            let key = known(import);
            admitted.contains_key(&key) || self.beneath.blocks.contains_key(&key)
        });
        drop(admitted);
        if !all {
            return (
                Shown {
                    block: Arc::new(block),
                    admitted: Err(refused(Wrong::NotAdmitted)),
                    blamed: None,
                },
                None,
            );
        }
        // What a block states of its levels is the walk's to write: the
        // walk reads the `max` of a sort of the block in work from the
        // block, so a table stated before it would be read unchecked.
        block.forget_levels();
        let (walked, asked, recorded, blamed, given) = {
            let stated = match Stated::of(&block) {
                Ok(stated) => stated,
                Err(reason) => {
                    return (
                        Shown {
                            block: Arc::new(block),
                            admitted: Err(refused(reason)),
                            blamed: None,
                        },
                        None,
                    );
                }
            };
            let keeping = Keeping::new(self.limits, Box::new(ranks));
            if tries.is_empty() {
                let (walked, asked, keeping) =
                    self.walk(&block, Frozen::new(&block), &stated, rows, keeping);
                let blamed = keeping.blamed();
                let recorded = keeping.finish();
                (walked, asked, recorded, blamed, Vec::new())
            } else {
                let trying = Trying::new(tries);
                let work = Frozen::trying(&block, &trying);
                let (walked, asked, keeping) = self.walk(&block, work, &stated, rows, keeping);
                let blamed = keeping.blamed();
                let recorded = keeping.finish();
                (walked, asked, recorded, blamed, trying.answers())
            }
        };
        // What the block states it read in a role is the walk's to keep
        // too: the rows its rules asked, so that the block states what it
        // read and no more. A lemma of a rule stays as stated.
        let asked: luminus_structures::Set<StatedRow> = asked.into_iter().collect();
        let read: Vec<bool> = block
            .rules()
            .iter()
            .map(|&mention| {
                stated_member(&block, mention)
                    .and_then(|(lemma, member)| role_of(lemma, member))
                    .is_none_or(|(stating, named)| {
                        asked.contains(&StatedRow::Stating(stating, named))
                    })
            })
            .collect();
        let mut read = read.into_iter();
        block.keep_rules(|_| read.next().unwrap_or(true));
        let (stated, blamed) = match recorded {
            Ok(recorded) => {
                recorded.state(&mut block);
                (Ok(()), blamed)
            }
            Err((reason, site)) => (Err(refused(reason)), site.or(blamed)),
        };
        // The ranks are evidence, and the only part of what the block
        // states that the walk did not derive.
        let checked = walked
            .and(stated)
            .and_then(|()| check_table(&block).map_err(refused));
        let block = Arc::new(block);
        let admitted = checked.map(|()| {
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
        (
            Shown {
                block,
                admitted,
                blamed,
            },
            Some(given),
        )
    }

    /// The walk of a block, read as `work`: each member typed by a check
    /// that keeps the facts about levels its rules ask, which it gives
    /// back.
    fn walk<'s>(
        &mut self,
        block: &'s Block,
        work: Frozen<'s>,
        stated: &'s Stated,
        rows: RowsInForce<'s>,
        keeping: Keeping<'s>,
    ) -> (Result<(), Refused>, Vec<StatedRow>, Keeping<'s>) {
        let region = std::mem::take(&mut self.region);
        let ((walked, asked), region, keeping) =
            Check::keeping(work.into(), region, self.limits, keeping, |check| {
                // The rules the block states, on every head it reads, and
                // the members of roles it states it read.
                check.rules_in_force(InForce::new(&stated.rules, None));
                check.reading_stated(&stated.mentions);
                check.rows_in_force(rows);
                // Before the first member, where the block was begun.
                check.stand_at(0, 0);
                let walked = Self::check_members(check, block);
                let asked = check.take_rows_asked();
                let walked = walked.and_then(|()| stated.as_read(rows, &asked));
                (walked, asked)
            });
        self.region = region;
        (walked, asked, keeping)
    }

    /// Admits a block that is its shape (a `type` that nothing binds,
    /// `language/syntax.md`, A `type` inside another value): where a
    /// block of the same shape, with the same `extra`, was admitted in
    /// the run or beneath it, that block is the answer, and this one is
    /// dropped; otherwise the block is admitted as `admit` does, and one
    /// that stands is that shape's from here on. `extra` is what the
    /// proposer adds to the key, compared and never read. A refused block
    /// is not kept, so each that is shown again is refused again: the
    /// same words get the same answer, whoever shows them first.
    ///
    /// Time: the words of the block, to read and compare its shape, and
    /// what `admit` costs where no block of the shape stands.
    pub fn admit_shape(
        &mut self,
        block: Block,
        extra: Vec<u8>,
        rows: RowsInForce<'_>,
        ranks: impl Ranks + 'static,
    ) -> Shown {
        let key = (block.shape(), extra);
        let found = |block: &Arc<Block>| Shown {
            block: Arc::clone(block),
            admitted: Ok(Admitted {
                block: Arc::clone(block),
            }),
            blamed: None,
        };
        if let Some(block) = self.beneath.shapes.get(&key) {
            return found(block);
        }
        if let Some(block) = self.shapes.lock().expect("no admission panics").get(&key) {
            return found(block);
        }
        let shown = self.admit(block, rows, ranks);
        if shown.admitted.is_err() {
            return shown;
        }
        // Another thread may have admitted the shape meanwhile: the first
        // kept is the shape's.
        let mut shapes = self.shapes.lock().expect("no admission panics");
        let kept = shapes
            .entry(key)
            .or_insert_with(|| Arc::clone(&shown.block));
        found(kept)
    }

    /// Types every member of a block, by the rules of a declaration.
    pub(crate) fn check_members<'s>(check: &mut Check<'s>, block: &Block) -> Result<(), Refused> {
        let refused = |member| {
            move |refusal| {
                let reason = match refusal {
                    Refusal::Wrong(reason) | Refusal::Differs(reason, _) => reason,
                    // A frozen block holds no unknown: its forms read
                    // `Never` where one would stand (`Read for Block`),
                    // and only the writer makes an open entry. So no rule
                    // of its walk waits, and one that did would leave the
                    // block not shown typed.
                    Refusal::Stuck(_) => Wrong::Malformed,
                };
                Refused {
                    member: Some(member),
                    reason,
                }
            }
        };
        let settle = |check: &mut Check<'s>, member| {
            let faults = check.settle().map_err(|reason| Refused {
                member: Some(member),
                reason,
            })?;
            match faults.iter().find(|fault| !fault.kind.is_warning()) {
                Some(fault) => Err(Refused {
                    member: Some(member),
                    reason: Wrong::Fault(fault.kind),
                }),
                None => Ok(()),
            }
        };
        // What a declaration owes of a class is asked once every member
        // is declared: a `type` has its class with its last constructor.
        let position = |member| {
            block.written(member).ok_or(Refused {
                member: Some(member),
                reason: Wrong::Position,
            })
        };
        // Each member is checked within the budgets of the run, or `n`
        // times each where the block states `budget(n)` on it.
        let run = check.limits();
        let within = |check: &mut Check<'s>, member| {
            check.within(run.times(block.budget(member)));
        };
        check.declaring(true);
        // What the declared type of each member mentions of its own
        // cycle, read against its binders, beside what its body does.
        let mut mentioned = Vec::new();
        let (mut declared, mut at) = (0, 0);
        for member in block.members() {
            within(check, member);
            at = position(member)?.declared;
            check.stand_at(at, declared);
            check.declare(member).map_err(refused(member))?;
            mentioned.push(check.take_mentions().map_err(|reason| Refused {
                member: Some(member),
                reason,
            })?);
            declared += 1;
        }
        // Every member is declared where what they owe is asked.
        check.stand_at(at, declared);
        check.declaring(false);
        if let Some(last) = block.members().last() {
            settle(check, last)?;
        }
        // Positivity is asked of the types of the block together, once
        // each is declared with its constructors.
        let formers: Vec<Member> = block
            .members()
            .filter(|member| matches!(block.declaration(*member), Some(Declaration::Former { .. })))
            .collect();
        check.stand_at(u32::MAX, u32::MAX);
        if let Some(last) = formers.last() {
            let broken = check.positive(&formers).map_err(refused(*last))?;
            if let Some((constructor, _)) = broken {
                return Err(Refused {
                    member: Some(constructor),
                    reason: Wrong::Positivity,
                });
            }
            let stored = check
                .stored_of_its_thread(&formers)
                .map_err(refused(*last))?;
            if let Some((constructor, _)) = stored {
                return Err(Refused {
                    member: Some(constructor),
                    reason: Wrong::OfItsThreadStored,
                });
            }
        }
        // The class a `type` states is read off all its constructors,
        // and so is the shape of a name the rules know.
        for member in block.members() {
            within(check, member);
            check.stated_class_fits(member).map_err(refused(member))?;
            check.proposition_holds(member).map_err(refused(member))?;
            check.stated_known(member).map_err(refused(member))?;
        }
        // A declared type runs nothing.
        check.take_reasons();
        let mut instances = crate::rules::copies::Cycles::default();
        for (member, mut mentions) in block.members().zip(mentioned) {
            within(check, member);
            check.stand_at(position(member)?.defined, u32::MAX);
            check.define(member).map_err(refused(member))?;
            settle(check, member)?;
            // Each call inside a cycle, in the declared type or the body,
            // is smaller by the lists stated.
            mentions.extend(check.take_mentions().map_err(|reason| Refused {
                member: Some(member),
                reason,
            })?);
            check
                .stated_termination(member, &mentions)
                .map_err(|reason| Refused {
                    member: Some(member),
                    reason,
                })?;
            for mention in &mentions {
                for handed in &mention.handed {
                    instances.hands(
                        (mention.caller, handed.from),
                        (mention.callee, handed.to),
                        handed.grows,
                        mention.caller,
                    );
                }
            }
            // What its body holds that may not end is stated.
            let not_ending = check.take_not_ending();
            check
                .stated_holds(member, &not_ending)
                .map_err(|reason| Refused {
                    member: Some(member),
                    reason,
                })?;
            // What is stated of the member is what its body shows.
            let reasons: Vec<Reason> = check
                .take_reasons()
                .into_iter()
                .map(|(_, reason)| reason)
                .collect();
            check
                .stated_action(member, &reasons)
                .map_err(|reason| Refused {
                    member: Some(member),
                    reason,
                })?;
        }
        // No instance binder grows around a cycle of the block.
        if let Some(&member) = instances.growing().first() {
            return Err(Refused {
                member: Some(member),
                reason: Wrong::InstanceGrows,
            });
        }
        // Each copy the block demands gives what it owes.
        let walked = check.copies_demanded().map_err(|reason| Refused {
            member: None,
            reason,
        })?;
        if let Some((stopped, member, _)) = walked.stopped.first() {
            return Err(Refused {
                member: *member,
                reason: Wrong::CopyFails(stopped.stopped()),
            });
        }
        Ok(())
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
