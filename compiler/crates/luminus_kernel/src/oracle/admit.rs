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
    Block, Class, Declaration, Form, Import, Known, Member, Never, OneKind, Read, Shape, Site,
    Stating, Tag, Target, Term,
};

use crate::oracle::facts::{Facts, Ranks, SearchesRanks};
use crate::oracle::tries::{Tried, Trying};
use crate::rules::action::Reason;
use crate::rules::check::Check;
use crate::rules::class::{Answer, Held};
use crate::rules::count::{FaultKind, Obligation};
use crate::rules::level::{Level, check_table};
use crate::rules::rules_in_force::{Rule, Rules, Symbol};
use crate::rules::run::{Conversion, Limits, Refusal, Run, Wrong};
use crate::rules::typed::Typed;
use crate::rules::typed::{Expected, Reads};
use crate::rules::value::{Environment, Global, Instance, Region, Value};
use luminus_structures::Map;

impl<'s, R: Run<'s>> Check<'s, R> {
    /// Checks the declared type of a member of the block in work: it is a
    /// type; that of a former ends in a sort; that of a constructor ends
    /// in its former at the constructor's own leading binders, whose types
    /// are those of the former's.
    ///
    /// # Errors
    ///
    /// What the rules refuse, and the unknown a rule waits on.
    pub fn declare(&mut self, member: Member) -> Result<(), Refusal<R::Unknown>> {
        let declaration = self
            .run
            .root()
            .declaration(member)
            .ok_or(Wrong::Undeclared)?;
        let type_ = declaration.type_();
        // The declared type of a definition is walked with its member in
        // work: a mention there of a member of its own cycle is one of its
        // own, read against the binders of the type (`termination.rs`).
        let own = matches!(
            declaration,
            Declaration::Definition { .. } | Declaration::Declared { .. }
        );
        if own {
            self.caller_begins(member, false);
            if self.run.root().tag(type_) == Tag::FunctionType {
                self.signature_first();
            }
        }
        let declared = self.declare_typed(member, declaration, type_);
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
    ) -> Result<(), Refusal<R::Unknown>> {
        self.enter_erased();
        // The kind of the type of a constructor says nothing: building a
        // value is no call, and the class of its type is not known until
        // every constructor is declared.
        let typed = match (declaration, self.run.root().tag(type_)) {
            (Declaration::Constructor { former, .. }, Tag::FunctionType) => {
                // Its first binders are the parameters of its former.
                let parameters = match self.run.root().declaration(former) {
                    Some(Declaration::Former { parameters, .. }) => parameters as usize,
                    _ => return Err(Wrong::Malformed.into()),
                };
                self.infer_function_type_levels(type_, Environment::EMPTY, Some(parameters))
                    .and_then(|(typed, levels)| self.is_sort(typed.type_()).map(|_| levels))
            }
            _ => {
                self.leave();
                self.declared_type(|check| {
                    let sort = check.infer(type_, Environment::EMPTY)?.type_();
                    Ok::<_, Refusal<R::Unknown>>(((), sort))
                })?;
                self.enter_erased();
                Ok(Vec::new())
            }
        };
        self.leave();
        let levels = typed?;
        if self.run.root().gives_proof(member) {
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
    /// is counted, and it is a type. `type_` walks it and answers what
    /// its driver keeps of it, and its type.
    ///
    /// # Errors
    ///
    /// `NotAType`, the unknown its type waits on, and what `type_`
    /// refuses.
    pub fn declared_type<T, E: From<Refusal<R::Unknown>>>(
        &mut self,
        type_: impl FnOnce(&mut Self) -> Result<(T, Value<R::Unknown>), E>,
    ) -> Result<T, E> {
        self.enter_erased();
        let walked = type_(self);
        self.leave();
        let (kept, sort) = walked?;
        self.is_sort(sort)?;
        Ok(kept)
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
        type_: Value<R::Unknown>,
        external: bool,
        mark: Option<Class>,
    ) -> Result<Declared, Refusal<R::Unknown>> {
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
    pub fn stated_class_fits(&mut self, former: Member) -> Result<(), Refusal<R::Unknown>> {
        let Some(Declaration::Former { type_, .. }) = self.run.root().declaration(former) else {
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
        let global = self.state.resolve(&self.run, root, Target::Own(former));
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
    pub fn define(&mut self, member: Member) -> Result<(), Refusal<R::Unknown>> {
        let declaration = self
            .run
            .root()
            .declaration(member)
            .ok_or(Wrong::Undeclared)?;
        let Declaration::Definition { body, .. } = declaration else {
            return Ok(());
        };
        let function = self.run.root().tag(body) == Tag::Function;
        self.caller_begins(member, function);
        let checked = self.body_of(member, |check, expected| {
            if check.acts_by_type(expected.type_())? {
                check.own_reason();
            }
            check.check(body, Environment::EMPTY, expected.type_())
        });
        self.caller_ends();
        checked.map(|_| ())
    }

    /// The rule of the body of a definition: it is walked at the type the
    /// member declares, where nothing runs. `body` walks it.
    ///
    /// # Errors
    ///
    /// `Undeclared`, and what `body` refuses.
    pub fn body_of<E: From<Refusal<R::Unknown>>>(
        &mut self,
        member: Member,
        body: impl FnOnce(&mut Self, Expected<R::Unknown>) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let type_ = match self.run.root().declaration(member) {
            Some(Declaration::Declared { type_ } | Declaration::Definition { type_, .. }) => type_,
            _ => return Err(E::from(Refusal::Wrong(Wrong::Undeclared))),
        };
        let expected = self
            .evaluate(type_, Environment::EMPTY)
            .map_err(|error| E::from(Refusal::from(error)))?;
        self.definition(expected, |check| body(check, Expected::of(expected)))
    }

    /// Whether a definition of a type is an action by that type alone: it
    /// is a function type that takes or gives a value used once (rule 6
    /// of Rules). O(the binders).
    ///
    /// # Errors
    ///
    /// What the classes of the binders refuse.
    pub fn acts_by_type(&mut self, type_: Value<R::Unknown>) -> Result<bool, Refusal<R::Unknown>> {
        match self.weak_head(type_)? {
            Value::FunctionType(_) => self.takes_or_gives_used_once(type_),
            _ => Ok(false),
        }
    }

    /// The rule of a former: its type ends in a sort, under binders of
    /// which the first `parameters` are its parameters.
    fn former(&mut self, type_: Term, parameters: u32) -> Result<(), Refusal<R::Unknown>> {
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
                    R::definable(self, level);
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
    ) -> Result<(), Refusal<R::Unknown>> {
        let root = self.state.root;
        let former = self.state.resolve(&self.run, root, Target::Own(former));
        let stated = self.state.parameters(&self.run, former)?;
        let former_type = self.state.type_by_rule(&self.run, former)?;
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
                    self.fits(found, expected)?;
                    self.fits(expected, found)?;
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
        type_: Value<R::Unknown>,
        former: Global,
        parameters: &[Value<R::Unknown>],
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
            if self.state.force(&self.run, argument)? != *parameter {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// Who reads the terms of the block an admission walks, and what it
/// does where the kernel's driver begins to walk one: the block itself,
/// which does nothing there, or a block with tries (`tries.rs`).
pub(crate) trait Reading<'s>: Sized {
    type Root: Read<Unknown = Never>;

    fn root(&self) -> &Self::Root;

    fn walks(
        _check: &mut Check<'s, Admission<'s, Self>>,
        _term: Term,
        _environment: Environment,
        _expected: Option<Value<Never>>,
    ) {
    }
}

impl<'s> Reading<'s> for &'s Block {
    type Root = Block;

    fn root(&self) -> &Block {
        self
    }
}

/// How an admission makes who reads its block, and what it gives back
/// of it once the walk ends.
pub(crate) trait MakeReading:
    Copy + luminus_structures::Shareable + luminus_rules::HoldsNoRegion
{
    type Reading<'b>: Reading<'b>;
    type Answers: luminus_structures::Shareable + luminus_rules::HoldsNoRegion;

    fn make(self, block: &Block) -> Self::Reading<'_>;

    fn answers(reading: Self::Reading<'_>) -> Self::Answers;
}

/// What the walk of a block's members found: whether they stand, what it
/// found of their levels and where a level is blamed, and what whoever
/// read the block gives back.
pub(crate) struct Walk<A> {
    pub(crate) walked: Result<(), Refused>,
    pub(crate) recorded: Result<crate::oracle::facts::Recorded, (Wrong, Option<Site>)>,
    pub(crate) blamed: Option<Site>,
    pub(crate) given: A,
}

/// The block read as it is.
#[derive(Clone, Copy)]
pub(crate) struct Plain;

impl MakeReading for Plain {
    type Reading<'b> = &'b Block;
    type Answers = ();

    fn make(self, block: &Block) -> &Block {
        block
    }

    fn answers(_: &Block) {}
}

/// The block read with tries.
#[derive(Clone, Copy)]
pub(crate) struct Tries<'t>(&'t [(Term, Term)]);

impl MakeReading for Tries<'_> {
    type Reading<'b> = Trying<'b>;
    type Answers = Vec<Tried>;

    fn make(self, block: &Block) -> Trying<'_> {
        Trying::new(block, self.0)
    }

    fn answers(reading: Trying<'_>) -> Vec<Tried> {
        reading.answers
    }
}

/// The kernel's run of the rules: over a frozen block, with no unknown.
pub(crate) struct Admission<'s, T = &'s Block> {
    block: &'s Block,
    /// Who reads its terms.
    pub(crate) reading: T,
    /// How many members have their declared type checked. A mention reads
    /// only those.
    declared: usize,
    /// The position, on the clock of the block, of the type or of the
    /// body in work.
    position: u32,
    /// The facts about levels the walk asked and that can stand.
    pub(crate) levels: Facts<'s>,
    /// Who finds the ranks, handed in by whoever proposes the block.
    pub(crate) ranks: Box<dyn Ranks + 's>,
    /// The rules of computation the block states it reads.
    stated: Option<&'s Stated>,
    /// It writes nothing.
    reads: Reads,
}

/// What a block states it reads beside what its terms mention: the
/// rules of computation, and the mention of each member stated, by the
/// role it is stated in and the member it names (`Known::stating`), the
/// lemma of a rule naming itself.
pub(crate) struct Stated {
    rules: Rules,
    mentions: Map<(Stating, Option<Symbol>), Term>,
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
            let Form::Mention(Target::Imported(import), _) = block.form(mention) else {
                return Err(Wrong::NoRule);
            };
            let (lemma, member) = block.imported(import);
            if let Some((stating, named)) = lemma.known(member).and_then(Known::stating) {
                let named = named.map(|named| {
                    let (of, named) = crate::rules::rules_in_force::named(lemma, named);
                    Symbol::of(of, named)
                });
                stated.mentions.insert((stating, named), mention);
                continue;
            }
            let rule = Rule::read(lemma, member).ok_or(Wrong::NoRule)?;
            // A rule with a condition is read by no conversion, so no
            // block states it.
            if !rule.read_by_conversion() {
                return Err(Wrong::NoRule);
            }
            stated.rules = stated.rules.with(Arc::new(rule));
            stated
                .mentions
                .insert((Stating::Rule, Some(Symbol::of(lemma, member))), mention);
        }
        Ok(stated)
    }
}

impl<'s, T: Reading<'s>> Admission<'s, T> {
    fn new(block: &'s Block, reading: T, levels: Facts<'s>, ranks: Box<dyn Ranks + 's>) -> Self {
        Self {
            block,
            reading,
            declared: 0,
            position: 0,
            levels,
            ranks,
            stated: None,
            reads: Reads,
        }
    }

    /// The same run, reading the rules the block states.
    pub(crate) fn reading(mut self, stated: &'s Stated) -> Self {
        self.stated = Some(stated);
        self
    }
}

impl<'s, T: Reading<'s>> Run<'s> for Admission<'s, T> {
    type Unknown = Never;
    type Place = ();
    type Root = T::Root;
    type Writing = Reads;

    fn root(&self) -> &T::Root {
        self.reading.root()
    }

    fn walks(
        check: &mut Check<'s, Self>,
        term: Term,
        environment: Environment,
        expected: Option<Value<Never>>,
    ) {
        T::walks(check, term, environment, expected);
    }

    fn writing(&mut self) -> &mut Reads {
        &mut self.reads
    }

    fn imported(&self, import: Import) -> (&'s Arc<Block>, Member) {
        self.block.imported(import)
    }

    fn declared(&self, member: Member) -> Option<Declaration> {
        let written = self.block.written(member)?;
        if member.index() >= self.declared || written.declared > self.position {
            return None;
        }
        let declaration = self.block.declaration(member)?;
        // A `type` declared ahead has no constructor before its
        // statement, as where the block was written: nothing is known yet
        // of its class there. A definition declared ahead is told apart
        // by whether its cycle is whole (`whole`).
        Some(match declaration {
            Declaration::Former { type_, .. } if written.defined > self.position => {
                Declaration::Declared { type_ }
            }
            declaration => declaration,
        })
    }

    fn whole(&self, member: Member) -> bool {
        self.block
            .termination(member)
            .is_some_and(|termination| termination.closed < self.position)
    }

    fn solution(&self, unknown: Never) -> Option<Term> {
        match unknown {}
    }

    fn any_rules(&self) -> bool {
        self.stated.is_some_and(|stated| !stated.rules.is_empty())
    }

    fn rules(&self, _head: Symbol) -> Option<&'s Rules> {
        self.stated
            .map(|stated| &stated.rules)
            .filter(|rules| !rules.is_empty())
    }

    fn address(&self) -> usize {
        std::ptr::from_ref(self.block) as usize
    }

    fn stated(
        &mut self,
        stating: Stating,
        named: Option<(&'s Arc<Block>, Member)>,
    ) -> Option<Term> {
        let stated = self.stated?;
        let named = named.map(|(block, member)| Symbol::of(block, member));
        stated.mentions.get(&(stating, named)).copied()
    }

    fn fact(
        check: &mut Check<'s, Self>,
        lower: Option<Level>,
        steps: u32,
        upper: Option<Level>,
    ) -> Result<bool, Wrong> {
        // A level under a mention that writes no site has no name.
        let sites = |level: Option<Level>| match level {
            None => Some(None),
            Some(level) => check.level_sites(level).map(Some),
        };
        let (Some(lower), Some(upper)) = (sites(lower), sites(upper)) else {
            return Ok(false);
        };
        let run = check.run_mut();
        run.levels
            .fact(&mut *run.ranks, lower.as_deref(), steps, upper.as_deref())
    }

    fn one(
        check: &mut Check<'s, Self>,
        left: Instance,
        right: Instance,
        kind: OneKind,
        member: Member,
    ) -> Result<bool, Wrong> {
        let (Some(left), Some(right)) = (check.instance_sites(left), check.instance_sites(right))
        else {
            return Ok(false);
        };
        let run = check.run_mut();
        run.levels.one(&mut *run.ranks, &left, &right, kind, member)
    }

    fn field(
        check: &mut Check<'s, Self>,
        lower: Option<Level>,
        steps: u32,
        sort: Level,
    ) -> Result<bool, Wrong> {
        let lower = match lower {
            None => Some(None),
            Some(level) => check.level_sites(level).map(Some),
        };
        let (Some(lower), Some(sort)) = (lower, check.level_sites(sort)) else {
            return Ok(false);
        };
        Ok(check.run_mut().levels.field(lower.as_deref(), steps, &sort))
    }

    fn definable(check: &mut Check<'s, Self>, level: Level) {
        if let Some(sites) = check.level_sites(level) {
            check.run_mut().levels.definable(&sites);
        }
    }

    fn facts_mark(&mut self) -> usize {
        self.levels.mark()
    }

    fn facts_undo(&mut self, mark: usize) {
        self.levels.undo(&mut *self.ranks, mark);
    }

    fn flexible(
        _check: &mut Check<'s, Self>,
        unknown: Never,
        _flexible: Value<Never>,
        _other: Value<Never>,
    ) -> Result<Conversion<Never>, Wrong> {
        match unknown {}
    }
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
    /// Time: the typing of the terms, what the ranks cost, and O(depth)
    /// lookups for each fact kept.
    pub fn admit(&mut self, block: Block, ranks: impl SearchesRanks) -> Shown {
        self.admit_ranked(block, &ranks)
    }

    /// `admit`, with who finds the ranks behind a reference: the walk is
    /// made here once, not in each crate that admits.
    fn admit_ranked(&mut self, block: Block, ranks: &dyn SearchesRanks) -> Shown {
        self.admit_reading(block, ranks, Plain).0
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
        ranks: impl SearchesRanks,
        tries: &[(Term, Term)],
    ) -> (Shown, Vec<Tried>) {
        let (shown, answers) = self.admit_tried(block, &ranks, tries);
        (
            shown,
            answers.unwrap_or_else(|| vec![Tried::NotWalked; tries.len()]),
        )
    }

    /// `admit_trying`, with the ranks boxed: the walk is made here once.
    fn admit_tried(
        &mut self,
        block: Block,
        ranks: &dyn SearchesRanks,
        tries: &[(Term, Term)],
    ) -> (Shown, Option<Vec<Tried>>) {
        self.admit_reading(block, ranks, Tries(tries))
    }

    /// The admission, with who reads the block: what it gives back once
    /// the walk ends, none where the block was refused before its walk.
    fn admit_reading<M: MakeReading>(
        &mut self,
        mut block: Block,
        ranks: &dyn SearchesRanks,
        reading: M,
    ) -> (Shown, Option<M::Answers>) {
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
        let (walked, recorded, blamed, given) = {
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
            let walk = crate::oracle::conductor::walk(&block, &stated, reading, self.limits, ranks);
            (walk.walked, walk.recorded, walk.blamed, walk.given)
        };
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
        crate::oracle::measure::measure(&mut block, checked);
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
        ranks: impl SearchesRanks,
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
        let shown = self.admit(block, ranks);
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

    /// The walk of a block's members, by a check of its own and a search
    /// for its ranks of its own, and what the walk found of its levels.
    pub(crate) fn walk_block<M: MakeReading>(
        block: &Block,
        stated: &Stated,
        reading: M,
        limits: Limits,
        ranks: Box<dyn Ranks + '_>,
    ) -> Walk<M::Answers> {
        let facts = Facts::new(block, limits);
        let run = Admission::new(block, reading.make(block), facts, ranks).reading(stated);
        let mut check = Check::new(run, Region::new(), limits);
        let walked = Self::check_members(&mut check, block);
        let (mut run, _) = check.finish();
        let blamed = run.levels.blamed;
        let recorded = run.levels.finish(&mut *run.ranks);
        Walk {
            walked,
            recorded,
            blamed,
            given: M::answers(run.reading),
        }
    }

    /// Types every member of a block, by the rules of a declaration.
    pub(crate) fn check_members<'s, T: Reading<'s>>(
        check: &mut Check<'s, Admission<'s, T>>,
        block: &Block,
    ) -> Result<(), Refused> {
        let refused = |member| {
            move |refusal| {
                let Refusal::Wrong(reason) = refusal;
                Refused {
                    member: Some(member),
                    reason,
                }
            }
        };
        let settle = |check: &mut Check<'s, Admission<'s, T>>, member| {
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
        let within = |check: &mut Check<'s, Admission<'s, T>>, member| {
            check.within(run.times(block.budget(member)));
        };
        check.declaring(true);
        // What the declared type of each member mentions of its own
        // cycle, read against its binders, beside what its body does.
        let mut mentioned = Vec::new();
        for member in block.members() {
            within(check, member);
            check.run_mut().position = position(member)?.declared;
            check.position_moved();
            check.declare(member).map_err(refused(member))?;
            mentioned.push(check.take_mentions().map_err(|reason| Refused {
                member: Some(member),
                reason,
            })?);
            check.run_mut().declared += 1;
        }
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
        check.run_mut().position = u32::MAX;
        check.position_moved();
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
            check.run_mut().position = position(member)?.defined;
            check.position_moved();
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
        if let Some((_, member, _)) = walked.stopped.first() {
            return Err(Refused {
                member: *member,
                reason: Wrong::CopyFails,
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
