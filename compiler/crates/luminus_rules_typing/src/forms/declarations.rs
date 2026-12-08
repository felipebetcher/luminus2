//! The rules of a declaration: of a type a declaration writes, of the
//! body of a definition, of a former and of a constructor, and what the
//! class of its type asks of a declared member (`language/syntax.md`,
//! Definitions, Inductive types). The checker drives each as it writes
//! the declaration (`luminus_checker`, `definition.rs`).
//!
//! Time: the typing of the type or the body each rule is given, and for
//! a body, O(1) where its type is the one its member declares as one
//! value, else the comparison of the two; for a constructor, O(its binders) beside what conversion of the types of
//! its parameters costs; for the class of a declared type, and for a
//! former at the type declared for it, O(its binders) beside conversion.
//! Space: what the check holds while the rule runs.

use crate::forms::proposition::PropositionForRules;
use crate::kernel::layer::Typing;
use crate::kernel::steps::in_attempt::InAttempt;
use crate::kernel::typed::TypedPartsForRules;
use crate::kernel::types::TypesForRules;
use luminus_rules_block_in_work::layer::HoldsWork;
use luminus_rules_conversion::layer::ConversionReads;
use luminus_rules_conversion::layer::HoldsConverting;
use luminus_rules_conversion::rules_only::ClassForRules;
use luminus_rules_conversion::rules_only::LevelForRules;
use luminus_rules_conversion::rules_only::TelescopeForRules;
use luminus_rules_use_count::layer::{HoldsCountKept, HoldsCounting};
use luminus_rules_use_count::rules_only::LogForRules;
use luminus_terms::{Class, Declaration, Member, Read, Target, Term};

use crate::kernel::steps::waiting::{Compared, Fitted};
use crate::kernel::typed::{Expected, Typed};
use crate::value::{Environment, Global, Value};
use luminus_rules_block_in_work::run::FaultKind;
use luminus_rules_block_in_work::run::{Refusal, Rule, Wrong};
use luminus_rules_conversion::class::{Answer, Held};
use luminus_rules_conversion::layer::Aside;
use luminus_rules_conversion::undecided::{Blocked, Comparison};
use luminus_rules_conversion::weak_head::Settled;
use luminus_rules_use_count::log::Obligation;

impl<'s> Typing<'_, 's> {
    /// The rule of a type a declaration writes: it stands where nothing
    /// is counted, and it is a type. Its first step: the erased position
    /// is entered, and the driver walks the type there and keeps it
    /// (`DeclaringType::answer`).
    pub fn declared_type(&mut self) -> InAttempt<DeclaringType> {
        self.count_kept_mut().enter_erased();
        InAttempt::made(&*self.work, DeclaringType { entered: () })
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
    /// The check keeps the first refusal, and the end of the block
    /// refuses by it (`BlockEnd::refused`), whatever the driver does
    /// with the answer.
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
        let declared = self.class_asked(type_, external, mark);
        if let Err(refusal) = &declared {
            self.kept.declaration_refuses(None, refusal);
        }
        declared
    }

    /// What `declared_class` answers, before it keeps a refusal.
    fn class_asked(
        &mut self,
        type_: Value,
        external: bool,
        mark: Option<Class>,
    ) -> Result<Declared, Refusal> {
        if let Some(mark) = mark {
            self.counting()
                .oblige(luminus_rules_use_count::log::Obligation::Fits { mark, type_ })?;
        }
        let mut result = self.converting().settled_head(type_)?;
        let mut kind = None;
        let mut binders = Vec::new();
        if result.function_type().is_some() {
            let mut telescope = self.converting().telescope(result.value())?;
            kind = Some(self.converting().telescope_kind(&telescope)?);
            let names = self
                .converting()
                .signature(&telescope)?
                .into_iter()
                .map(|sign| sign.name);
            // Only tracked functions pass on the token of an invariant that
            // is open (`language/concurrency.md`, Invariants): a binder in
            // the program of one that runs, and its result, hold none.
            let runs = kind == Some(luminus_terms::Kind::Runs);
            for name in names {
                let binder = self.converting().next_binder(&telescope)?;
                let parameter = self.converting().parameter(&telescope)?;
                let sort = self
                    .converting()
                    .settled_head(parameter)?
                    .sort_parts()
                    .is_some();
                binders.push((name, sort));
                if runs && !binder.constant {
                    self.counting().oblige(Obligation::NoOpened {
                        mark: binder.mark,
                        type_: parameter,
                    })?;
                }
                self.converting().bind(&mut telescope)?;
            }
            let under = self.converting().result(&telescope)?;
            if runs {
                self.counting().oblige(Obligation::NoOpened {
                    mark: None,
                    type_: under,
                })?;
            }
            result = self.converting().settled_head(under)?;
        }
        if let Some((class, _)) = result.sort_parts() {
            return match class {
                None if external => Err(Wrong::Fault(FaultKind::BareType).into()),
                _ => Ok(Declared::Sort { class, binders }),
            };
        }
        if let Some(kind) = kind {
            return Ok(Declared::Function(kind));
        }
        let nothing_gives = match mark {
            Some(mark) => self
                .converting()
                .held(Some(mark), type_, Held::Linear)?
                .once(),
            None => self.converting().class_of(type_)?.used_once != Answer::No,
        };
        // A declared value in the program is an address the linker
        // gives; of any other `free` type, each mention would be a
        // hidden load.
        let in_program = match mark {
            Some(Class::Ghost | Class::Tracked) => false,
            _ => {
                let class = self.converting().class_of(type_)?;
                class.in_program == luminus_rules_conversion::class::Answer::Yes
                    && class.used_once == luminus_rules_conversion::class::Answer::No
            }
        };
        let address = matches!(
            self.converting().known_head(type_)?,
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

    /// The binders of the former a declared type gives, each with its
    /// name and whether it is of a sort: none where the type gives no
    /// sort under its binders. A read that makes nothing. O(its binders).
    ///
    /// # Errors
    ///
    /// What reading the type refuses.
    pub fn former_binders(&mut self, type_: Value) -> Result<Vec<(Option<String>, bool)>, Refusal> {
        let result = self.converting().settled_head(type_)?;
        if result.function_type().is_none() {
            return Ok(Vec::new());
        }
        let mut telescope = self.converting().telescope(result.value())?;
        let names: Vec<Option<String>> = self
            .converting()
            .signature(&telescope)?
            .into_iter()
            .map(|sign| sign.name)
            .collect();
        let mut binders = Vec::new();
        for name in names {
            let parameter = self.converting().parameter(&telescope)?;
            let sort = self
                .converting()
                .settled_head(parameter)?
                .sort_parts()
                .is_some();
            binders.push((name, sort));
            self.converting().bind(&mut telescope)?;
        }
        let under = self.converting().result(&telescope)?;
        Ok(match self.converting().settled_head(under)?.sort_parts() {
            Some(_) => binders,
            None => Vec::new(),
        })
    }

    /// A type at its weak head, or the result of a function type under a
    /// variable of each of its binders, with them. O(its binders).
    fn under_binders(
        &mut self,
        type_: Value,
    ) -> Result<
        (
            Settled,
            Option<luminus_rules_conversion::telescope::Telescope>,
        ),
        Refusal,
    > {
        let result = self.converting().settled_head(type_)?;
        if result.function_type().is_none() {
            return Ok((result, None));
        }
        let mut binders = self.converting().telescope(result.value())?;
        self.open_binders(&mut binders)?;
        let under = self.converting().result(&binders)?;
        Ok((self.converting().settled_head(under)?, Some(binders)))
    }

    /// The class the sort a declared type ends in writes, under its
    /// binders: the class a `type` declared at that type has where it
    /// writes none (`language/syntax.md`, Inductive types). None where
    /// the sort writes none, or the type ends in no sort. The type is
    /// read as it stands, through what is solved: one that leaves its
    /// sort to find, a hole, writes no class, and the `type` has the one
    /// it has of itself, its mark or its fields, as a `type` with no
    /// declared type. The former then stands at the declared type
    /// (`stands_at_declared`), which fills the hole with the former's own
    /// type, of that class; a hole solved first, after this reading and
    /// before that comparison, to a sort of another class is a sort apart
    /// from the former's there, and refused. So the reading never gives a
    /// `type` a class its declared type does not write. O(its binders).
    ///
    /// # Errors
    ///
    /// What reading the type refuses.
    // tidy(as_it_stands): the class a declared type writes: one that leaves its sort to find writes
    // none, and the former fills it with its own type where it stands at it (`stands_at_declared`),
    // which refuses a sort of another class
    pub fn class_declared(&mut self, type_: Value) -> Result<Option<Class>, Refusal> {
        let mut result = self.converting().weak_head(type_)?;
        if result.as_it_stands().function_type().is_some() {
            let mut binders = self.converting().telescope(result)?;
            self.open_binders(&mut binders)?;
            let under = self.converting().result(&binders)?;
            result = self.converting().weak_head(under)?;
        }
        Ok(match result.as_it_stands().sort_parts() {
            Some((class, _)) => class,
            None => None,
        })
    }

    /// The rule of the body of a definition: it is walked at the type the
    /// member declares, where nothing runs. Its first step: the position
    /// of the value is entered, and the driver walks the body there at the
    /// type it asks (`DefiningBody::answer`).
    ///
    /// # Errors
    ///
    /// `Undeclared`.
    pub fn body_of(&mut self, member: Member) -> Result<InAttempt<DefiningBody>, Refusal> {
        let type_ = match self.writer.declaration(member) {
            Some(Declaration::Declared { type_ } | Declaration::Definition { type_, .. }) => type_,
            _ => return Err(Wrong::Undeclared.into()),
        };
        let expected = self.working().evaluate(type_, Environment::EMPTY)?;
        let begun = self.counting().definition_begins(expected);
        let expected = self.expected(expected);
        Ok(InAttempt::made(
            &*self.work,
            DefiningBody {
                member,
                expected,
                begun,
            },
        ))
    }

    /// The rule of the body of a definition whose type was found with
    /// it: a function that wrote its signature, or a value whose type the
    /// rules found (`Check::found_definition`), whose member was declared
    /// at that type since. The body is of the type the member declares
    /// (`body_fits`), and is the member's from here on.
    ///
    /// # Errors
    ///
    /// `Undeclared` where the member declares no type, `Misplaced` where
    /// the body was made in an attempt given up, and the two types where
    /// they do not fit.
    pub fn body_at_declared(&mut self, member: Member, body: Typed) -> Result<Defined, Refusal> {
        self.work.alive(body.attempt())?;
        let type_ = match self.writer.declaration(member) {
            Some(Declaration::Declared { type_ } | Declaration::Definition { type_, .. }) => type_,
            _ => return Err(Wrong::Undeclared.into()),
        };
        let declared = self.working().evaluate(type_, Environment::EMPTY)?;
        self.body_fits(&body, declared)?;
        Ok(Defined { member, body })
    }

    /// A body is of the type its member declares: one value where the
    /// driver walked it at that type, else the two fit, a comparison
    /// conversion leaves blocked owed to the end of the block. O(1)
    /// where they are one value, else the comparison.
    ///
    /// # Errors
    ///
    /// The two types where they do not fit.
    fn body_fits(&mut self, body: &Typed, declared: Value) -> Result<(), Refusal> {
        if body.type_() == declared {
            return Ok(());
        }
        match self.fit_or_waits(body.type_(), declared)? {
            crate::kernel::steps::waiting::Compared::Holds => Ok(()),
            crate::kernel::steps::waiting::Compared::Waits(blocked, comparison) => {
                let waits_on = self.first_waits_on(blocked);
                self.owe(comparison, waits_on);
                Ok(())
            }
        }
    }

    /// Whether a definition of a type is an action by that type alone: it
    /// is a function type that takes or gives a value used once (rule 6
    /// of Rules). O(the binders).
    ///
    /// # Errors
    ///
    /// What the classes of the binders refuse.
    pub fn acts_by_type(&mut self, type_: Value) -> Result<bool, Refusal> {
        match self.converting().settled_head(type_)?.function_type() {
            Some(_) => self.converting().takes_or_gives_used_once(type_),
            None => Ok(false),
        }
    }

    /// Says that the statement in work declares a `type`: from here to
    /// its end, what a rule owes of a class is asked at the replay, since
    /// a `type` has its class once its last constructor is declared. It
    /// only defers a question, so whoever drives may say it early; the
    /// end of the statement says it no more (`ends.rs`).
    pub fn declares_types(&mut self) {
        self.count_kept_mut().declares(true);
    }

    /// The rule of a former of a block being written, of a type a rule
    /// typed, with `parameters` parameters and the bytes of the tag an
    /// attribute fixes. Where the member is declared ahead, by a forward
    /// declaration or by the type its definition writes, it stands at
    /// that type (`stands_at_declared`), which the rule reads of the
    /// member's declaration itself. Its next steps are
    /// its constructors (`Forming::declare_constructor`), then its end
    /// (`Forming::ends`): until then its class is not final, which the
    /// rules read (`state.forming`), and the statement does not end while
    /// it is. The answer holds each comparison with the declared type
    /// that waits on an unknown, which the driver solves from and the
    /// rules ask again (`Fitted::answered`): a hole in the declared type
    /// is filled by the type of the former, as a hole in the type of a
    /// definition is by its body.
    ///
    /// # Errors
    ///
    /// What the rule of a former refuses, what `stands_at_declared`
    /// refuses, and `Malformed` where the member is declared otherwise
    /// than ahead.
    pub fn declare_former(
        &mut self,
        member: Member,
        type_: &Typed,
        parameters: u32,
        tag: Option<luminus_terms::TagWidth>,
    ) -> Result<Fitted<InAttempt<Forming>>, Refusal> {
        let declared = match self.writer.declaration(member) {
            None => None,
            Some(Declaration::Declared { type_ }) => Some(type_),
            Some(_) => return Err(Wrong::malformed().into()),
        };
        let declared = match declared {
            Some(declared) => Some(self.working().evaluate(declared, Environment::EMPTY)?),
            None => None,
        };
        self.write_former(member, type_, parameters, tag);
        self.former(type_.term(), parameters)?;
        self.count_kept_mut().declares(true);
        let waiting = match declared {
            Some(declared) => {
                let type_ = self.working().evaluate(type_.term(), Environment::EMPTY)?;
                self.stands_at_declared(member, type_, declared)?
            }
            None => Vec::new(),
        };
        self.machine.forming(Some(member));
        let forming = InAttempt::made(&*self.work, Forming { former: member });
        Ok(Fitted::new(forming, waiting, false))
    }

    /// The rule of a former with a declared type (`language/syntax.md`,
    /// Inductive types): the former, of the type its `type` gives, stands
    /// where the declared type is asked, as a value does. Binder for
    /// binder the two are one, of one kind, each binder of one mark and
    /// of one type at the same levels, as the parameters of a constructor
    /// are; under them the former at its binders belongs to the sort
    /// declared, at a level as low or lower and by its class
    /// (`has_type_or_waits`). Where the declared type is not a function
    /// type as it stands, an unknown among them, the two are compared
    /// whole, as any type found with a type expected. A type that does not
    /// fit is refused with the two whole. Each comparison that waits on
    /// an unknown is the answer, for the driver to solve from. Asked while
    /// the statement declares, so what the class owes is asked once the
    /// `type` has its last constructor. O(its binders) beside conversion.
    // tidy(as_it_stands): a former at its declared type: two function types are compared binder for
    // binder; any other pair, an unknown among them, is compared whole, which waits on it
    // (`has_type_or_waits`)
    fn stands_at_declared(
        &mut self,
        former: Member,
        type_: Value,
        declared: Value,
    ) -> Result<Vec<(Blocked, Comparison)>, Refusal> {
        let differ = || {
            Refusal::Differs(
                Wrong::Mismatch,
                luminus_rules_block_in_work::run::Differ {
                    found: type_,
                    expected: declared,
                    failed: None,
                },
            )
        };
        let whole = |refusal: Refusal| match refusal.is_mismatch() {
            true => differ(),
            false => refusal,
        };
        let root = self.machine.root();
        let global = self.machine.resolve(self.writer, root, Target::Own(former));
        let mention = self.machine.by_rule(global)?;
        let mut waiting = Vec::new();
        let (found, expected) = (
            self.converting().weak_head(type_)?,
            self.converting().weak_head(declared)?,
        );
        let functions = (
            found.as_it_stands().function_type(),
            expected.as_it_stands().function_type(),
        );
        let mut telescopes = None;
        let (found, expected, arguments) = match functions {
            (Some(_), Some(_)) => {
                let mut own = self.converting().telescope(found)?;
                let mut asked = self.converting().telescope(expected)?;
                if own.count() != asked.count() {
                    return Err(differ());
                }
                for _ in 0..own.count() {
                    let (mine, theirs) = (
                        self.converting().next_binder(&own)?,
                        self.converting().next_binder(&asked)?,
                    );
                    if (mine.mark, mine.constant) != (theirs.mark, theirs.constant) {
                        return Err(differ());
                    }
                    let (mine, theirs) = (
                        self.converting().parameter(&own)?,
                        self.converting().parameter(&asked)?,
                    );
                    for (found, expected) in [(mine, theirs), (theirs, mine)] {
                        match self.fit_or_waits(found, expected).map_err(whole)? {
                            Compared::Holds => {}
                            Compared::Waits(blocked, comparison) => {
                                waiting.push((blocked, comparison));
                            }
                        }
                    }
                    let variable = self.converting().bind(&mut own)?;
                    self.converting().give(&mut asked, variable)?;
                }
                let given = self.converting().given(&own);
                let results = (
                    self.converting().result(&own)?,
                    self.converting().result(&asked)?,
                );
                telescopes = Some((own, asked));
                (results.0, results.1, Some(given))
            }
            (Some(_), None) | (None, Some(_) | None) => (found, expected, None),
        };
        let value = self.machine.member_at(
            self.writer,
            crate::value::RigidNode::new(mention, arguments),
        )?;
        match self
            .has_type_or_waits(found, expected, |_| Ok::<_, Refusal>(value))
            .map_err(whole)?
        {
            // The kinds, once the results are known: a kind the declared
            // type does not write is read from its result.
            Compared::Holds => {
                if let Some((own, asked)) = telescopes
                    && self.converting().telescope_kind(&own)?
                        != self.converting().telescope_kind(&asked)?
                {
                    return Err(differ());
                }
            }
            // A result that waits: the two function types are compared
            // whole, which compares their kinds once their parts are one.
            Compared::Waits(blocked, comparison) => {
                let compared = match telescopes {
                    None => Compared::Waits(blocked, comparison),
                    Some(_) => self.fit_or_waits(type_, declared).map_err(whole)?,
                };
                match compared {
                    Compared::Holds => {}
                    Compared::Waits(blocked, comparison) => waiting.push((blocked, comparison)),
                }
            }
        }
        Ok(waiting)
    }

    /// The rule of a former: its type ends in a sort, under binders of
    /// which the first `parameters` are its parameters.
    fn former(&mut self, type_: Term, parameters: u32) -> Result<(), Refusal> {
        let type_ = self.working().evaluate(type_, Environment::EMPTY)?;
        let settled = self.converting().settled_head(type_)?;
        let result = if settled.function_type().is_some() {
            let mut telescope = self.converting().telescope(type_)?;
            if telescope.count() < parameters {
                return Err(Wrong::FormerType.into());
            }
            self.open_binders(&mut telescope)?;
            self.converting().result(&telescope)?
        } else if parameters == 0 {
            settled.value()
        } else {
            return Err(Wrong::FormerType.into());
        };
        match self.converting().settled_head(result)?.sort_parts() {
            Some((_, level)) => {
                if let Some(level) = self.converting().one_level(level) {
                    self.converting().sort_definable(level);
                }
                Ok(())
            }
            None => Err(Wrong::FormerType.into()),
        }
    }

    /// The rule of a constructor: its first binders are the parameters
    /// of its former, of the same types; the rest are its fields; and
    /// its result is the former at those parameters, as variables, and
    /// at an index for each binder the former has beyond them. `levels`
    /// holds the level of the sort of each of its binders: the `type` is
    /// at least at the level of every field, its parameters not counting.
    /// What a value of it applied holds is read off its declaration
    /// (`State::constructor_shape`), which must count the binders its
    /// type has.
    fn constructor(
        &mut self,
        constructor: Member,
        type_: Term,
        former: Member,
        levels: &[luminus_rules_conversion::level::Found],
    ) -> Result<(), Refusal> {
        let root = self.machine.root();
        let former = self.machine.resolve(self.writer, root, Target::Own(former));
        let stated = self.machine.parameters(self.writer, former)?;
        let former_type = self.machine.type_by_rule(self.writer, former)?;
        let type_ = self.working().evaluate(type_, Environment::EMPTY)?;
        let mut parameters = Vec::new();
        let mut of_former = match self.converting().settled_head(former_type)?.function_type() {
            Some(_) => Some(self.converting().telescope(former_type)?),
            None => None,
        };
        let mut takes = 0;
        let settled = self.converting().settled_head(type_)?;
        let result = if settled.function_type().is_some() {
            let mut own = self.converting().telescope(type_)?;
            takes = own.count();
            if own.count() < stated {
                return Err(Wrong::malformed().into());
            }
            for _ in 0..stated {
                let of_former = of_former.as_mut().ok_or(Wrong::malformed())?;
                let expected = self.converting().parameter(of_former)?;
                let found = self.converting().parameter(&own)?;
                // Of the same type, at the same levels: a field that
                // reads a parameter stands at the level the former's
                // parameter has, so the `type` is at least there.
                self.fits_alone(found, expected)?;
                self.fits_alone(expected, found)?;
                let variable = self.converting().bind(&mut own)?;
                self.converting().give(of_former, variable)?;
                parameters.push(Value::from(variable));
            }
            self.open_binders(&mut own)?;
            self.converting().result(&own)?
        } else if stated == 0 {
            settled.value()
        } else {
            return Err(Wrong::malformed().into());
        };
        let binders = of_former.as_ref().map_or(0, |of_former| of_former.count());
        if !self.is_former_at(result, former, &parameters, binders)? {
            // The result written is not the `type` at its parameters: the
            // two, the former at the parameters expected.
            let mention = self.machine.by_rule(former)?;
            let given = of_former
                .as_ref()
                .filter(|_| stated > 0)
                .map(|of_former| self.converting().given(of_former));
            let expected = self
                .machine
                .member_at(self.writer, crate::value::RigidNode::new(mention, given))?;
            return Err(Refusal::Differs(
                Wrong::ConstructorResult,
                luminus_rules_block_in_work::run::Differ {
                    found: result,
                    expected,
                    failed: None,
                },
            ));
        }
        let constructor = self
            .machine
            .resolve(self.writer, root, Target::Own(constructor));
        let mention = self.machine.by_rule(constructor)?;
        match self.machine.constructor_shape(self.writer, mention) {
            Ok(Some(shape)) if shape.parameters() + shape.fields() == takes => {}
            Ok(_) | Err(luminus_values::limits::Wrong::Malformed(_)) => {
                return Err(Wrong::malformed().into());
            }
            Err(wrong) => return Err(wrong.into()),
        }
        let sort = match &mut of_former {
            Some(of_former) => {
                self.open_binders(of_former)?;
                self.converting().result(of_former)?
            }
            None => former_type,
        };
        let Some((_, sort)) = self.converting().settled_head(sort)?.sort_parts() else {
            return Err(Wrong::FormerType.into());
        };
        let fields = levels.get(parameters.len()..).unwrap_or(&[]);
        self.converting().fields_at_most(fields, sort)
    }

    /// Whether a type is a former at exactly these variables for its
    /// parameters, and at `binders` arguments in all.
    fn is_former_at(
        &mut self,
        type_: Value,
        former: Global,
        parameters: &[Value],
        binders: u32,
    ) -> Rule<bool> {
        let Some(rigid) = self
            .converting()
            .settled_head(type_)?
            .member_applied(self.machine.region())
        else {
            return Ok(false);
        };
        let given = rigid.given();
        let count = given.count();
        if !self.machine.same_global(rigid.global(), former) || count != binders {
            return Ok(false);
        }
        for (position, parameter) in parameters.iter().enumerate() {
            let argument = self.machine.region().argument(given, position as u32);
            let argument = argument.ok_or(Wrong::malformed())?;
            if self.machine.force(self.writer, argument)? != *parameter {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A `type` whose constructors are being declared (`Check::declare_former`):
/// its class is not final.
#[must_use]
#[derive(Debug)]
pub struct Forming {
    former: Member,
}

impl InAttempt<Forming> {
    /// Declares a constructor of the former, of a type a rule typed, by
    /// the rule of a constructor, with its name where the source names
    /// it, which the block holds: the names of the constructors of a
    /// `type` that nothing binds are part of its shape.
    ///
    /// # Errors
    ///
    /// What the rule of a constructor refuses.
    pub fn declare_constructor<'s>(
        &self,
        check: &mut Typing<'_, 's>,
        member: Member,
        type_: &Typed,
        name: Option<&str>,
    ) -> Result<(), Refusal> {
        let former = self.read(&*check.work)?.former;
        check.write_constructor(member, former, type_, name);
        let levels = check.kept.field_levels_of(type_.term());
        check.constructor(member, type_.term(), former, &levels)
    }

    /// The former has its last constructor: its class is final, and the
    /// kinds that read it while it lacked some are found
    /// (`Check::kinds_owed`). What its stated class and its proposition
    /// ask is next (`Formed::judged`), once what the kinds woke is taken
    /// up; the statement does not end before.
    ///
    /// # Errors
    ///
    /// What finding the kinds refuses.
    pub fn ends<'s>(self, check: &mut Typing<'_, 's>) -> Result<InAttempt<Formed>, Refusal> {
        let former = self.taken(&*check.work)?.former;
        check.machine.forming(None);
        check.kept.judging_begins(former);
        check.counting().kinds_owed()?;
        Ok(InAttempt::made(&*check.work, Formed { former }))
    }
}

/// A `type` that has its last constructor (`Forming::ends`), whose stated
/// class and proposition are asked next.
#[must_use]
#[derive(Debug)]
pub struct Formed {
    former: Member,
}

impl InAttempt<Formed> {
    /// Asks what its stated class and the `proposition` it states ask of
    /// its fields (`Check::former_ends`). The check keeps the first
    /// refusal, and the end of the block refuses by it
    /// (`BlockEnd::refused`), whatever the driver does with the answer.
    ///
    /// # Errors
    ///
    /// `MarkDoesNotFit`, `FieldNotObjective`, and what the classes refuse.
    pub fn judged<'s>(self, check: &mut Typing<'_, 's>) -> Result<(), Refusal> {
        let former = self.taken(&*check.work)?.former;
        check.kept.judging_ended();
        let judged = check.former_ends(former);
        if let Err(refusal) = &judged {
            check.kept.declaration_refuses(Some(former), refusal);
        }
        judged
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

impl InAttempt<DeclaringType> {
    /// The type, walked in the position entered: it is a type, taken
    /// there, and handed back for the driver to keep.
    ///
    /// # Errors
    ///
    /// `NotAType`, and the unknown its type waits on.
    pub fn answer<'s>(self, check: &mut Typing<'_, 's>, type_: Typed) -> Result<Typed, Refusal> {
        let DeclaringType { entered: () } = self.taken(&*check.work)?;
        check.take(&type_)?;
        check.count_kept_mut().leave();
        check.is_sort(type_.type_())?;
        Ok(type_)
    }
}

/// The first step of the rule of the body of a definition
/// (`Check::body_of`): the position of its value is entered.
#[must_use]
pub struct DefiningBody {
    member: Member,
    expected: Expected,
    begun: luminus_rules_use_count::log::DefinitionBegun,
}

impl DefiningBody {
    /// The type the body is asked at: the one the member declares.
    #[must_use]
    pub fn expected(&self) -> Expected {
        self.expected
    }
}

impl InAttempt<DefiningBody> {
    /// The body, walked at the type asked: it is of that type
    /// (`body_fits`), taken in the position of the value, computed where
    /// the definition is of class `free`, and the member's from here on.
    ///
    /// # Errors
    ///
    /// `Misplaced`, also where the step was made in an attempt given up,
    /// and the two types where the body is not of the type asked.
    pub fn answer<'s>(self, check: &mut Typing<'_, 's>, body: Typed) -> Result<Defined, Refusal> {
        let defining = self.taken(&*check.work)?;
        let asked = check.asked_at(defining.expected)?;
        check.work.alive(body.attempt())?;
        check.body_fits(&body, asked)?;
        check.definition_ends(defining.begun, &body)?;
        Ok(Defined {
            member: defining.member,
            body,
        })
    }
}

/// The body of a definition as a rule took it, at the type its member
/// declares (`DefiningBody::answer`, `Check::body_at_declared`): the one
/// thing a statement ends with (`Check::statement_ends`). Only those two
/// make one, so a body given under another member, or not of its
/// member's type, cannot be written.
#[must_use]
pub struct Defined {
    member: Member,
    body: Typed,
}

impl Defined {
    /// The member defined.
    pub fn member(&self) -> Member {
        self.member
    }

    /// Its body.
    pub fn body(&self) -> &Typed {
        &self.body
    }
}

impl<'s> Typing<'_, 's> {
    /// Asks of a `type` that has its last constructor what its stated
    /// class and a `proposition` it states ask of its fields. Where what
    /// was read is not final, a `type` of the block that lacks
    /// constructors, it is asked again where the block ends.
    ///
    /// # Errors
    ///
    /// `MarkDoesNotFit`, `FieldNotObjective`, and what the classes refuse.
    fn former_ends(&mut self, former: Member) -> Result<(), Refusal> {
        let asked = self.answered(|check| {
            check
                .stated_class_fits(former)
                .and_then(|()| check.proposition_holds(former))
        });
        match asked {
            luminus_rules_conversion::class::Answered::NotFinal(_) => {
                self.kept.former_owed(former);
                Ok(())
            }
            luminus_rules_conversion::class::Answered::Final(asked) => asked,
        }
    }
}

/// What of this module the layers of the rules above the count run, and
/// whoever drives the rules cannot: `luminus_rules` does not re-export it.
/// Each method is written once, in the `impl` below.
pub trait DeclarationsForRules<'s> {
    /// Checks that a `type` that states a class may have it: one written
    /// `free` has no field used once
    /// (`language/syntax.md`, Inductive types). It is asked once every
    /// constructor of the type is declared.
    ///
    /// # Errors
    ///
    /// `FreeTypeFieldUsedOnce`, and what `class_of` refuses.
    fn stated_class_fits(&mut self, former: Member) -> Result<(), Refusal>;
}

impl<'s> DeclarationsForRules<'s> for Typing<'_, 's> {
    fn stated_class_fits(&mut self, former: Member) -> Result<(), Refusal> {
        let Some((type_, _, _)) = self
            .writer
            .declaration(former)
            .and_then(Declaration::former)
        else {
            return Ok(());
        };
        let type_ = self.working().evaluate(type_, Environment::EMPTY)?;
        let (result, telescope) = self.under_binders(type_)?;
        if !matches!(result.sort_parts(), Some((Some(Class::Free), _))) {
            return Ok(());
        }
        let root = self.machine.root();
        let global = self.machine.resolve(self.writer, root, Target::Own(former));
        if self
            .converting()
            .fields_used_once(global, telescope.as_ref())?
        {
            return Err(Wrong::Fault(FaultKind::FreeTypeFieldUsedOnce).into());
        }
        Ok(())
    }
}
