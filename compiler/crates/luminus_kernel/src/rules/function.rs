//! Functions (`language/theory.md`, Functions): a function type, a
//! function and a call.

use luminus_terms::*;

use crate::rules::action::*;
use crate::rules::check::Check;
use crate::rules::convert::Next;
use crate::rules::count::*;
use crate::rules::door::Door;
use crate::rules::evaluate::Control;
use crate::rules::extension::{Extension, Table};
use crate::rules::level::*;
use crate::rules::run::*;
use crate::rules::typed::*;
use crate::rules::typing::*;
use crate::rules::value::*;
// One name of two modules, as the rules here mean it.
use crate::rules::class::Held;
use crate::rules::typed::Over;
use crate::rules::typing::Binds;

type Rule<'s, T, R> = Result<T, Refusal<<R as Run<'s>>::Unknown>>;

/// The rules of functions.
pub struct Functions;

impl<'s, R: Run<'s>> Extension<'s, R> for Functions {
    const RULES: Table<'s, R> = Table::<'s, R>::of("functions")
        .evaluates(Tag::FunctionType, "a function type", |state, _, closure| {
            Ok(Control::Return(Value::FunctionType(
                state.region.closure(closure),
            )))
        })
        .evaluates(Tag::Function, "a function", |state, _, closure| {
            Ok(Control::Return(Value::Function(
                state.region.closure(closure),
            )))
        })
        // The arguments are given their values, and the function is
        // entered with the call waiting for its value.
        .evaluates(Tag::Application, "a call", |state, run, closure| {
            let Form::Application {
                function,
                arguments,
            } = state.form_at(run, closure)
            else {
                return Err(Wrong::Malformed);
            };
            let given = state.arguments_of(run, closure, arguments.len(), arguments.iter())?;
            Ok(Control::EnterFor(
                ClosureNode {
                    term: function,
                    ..closure
                },
                Elimination::Apply(given),
            ))
        })
        .eliminates(
            EliminationKind::Apply,
            "a function given its arguments",
            |state, run, value, elimination| {
                let Elimination::Apply(arguments) = elimination else {
                    return Err(Wrong::Malformed);
                };
                state.apply(run, value, arguments)
            },
        )
        .spine(
            EliminationKind::Apply,
            "two calls that wait",
            false,
            Check::same_applied,
        )
        .apart(
            &[crate::rules::convert::Compared::FunctionType],
            &[
                crate::rules::convert::Compared::Sort,
                crate::rules::convert::Compared::Function,
                crate::rules::convert::Compared::Rigid,
                crate::rules::convert::Compared::TupleType,
                crate::rules::convert::Compared::Tuple,
                crate::rules::convert::Compared::Word,
                crate::rules::convert::Compared::List,
                crate::rules::convert::Compared::Other,
            ],
        )
        .apart(
            &[crate::rules::convert::Compared::Function],
            &[
                crate::rules::convert::Compared::Sort,
                crate::rules::convert::Compared::FunctionType,
                crate::rules::convert::Compared::Rigid,
                crate::rules::convert::Compared::TupleType,
                crate::rules::convert::Compared::Tuple,
                crate::rules::convert::Compared::Word,
                crate::rules::convert::Compared::List,
                crate::rules::convert::Compared::Other,
            ],
        )
        .decides(
            &[crate::rules::convert::Compared::Over],
            &[crate::rules::convert::Compared::Over],
            "two row types",
            |check, left, right, mode, _| check.decide_rows(left, right, mode),
        )
        .decides(
            &[crate::rules::convert::Compared::Over],
            crate::rules::convert::Compared::BESIDE_OVER,
            "a row type against a type",
            |check, left, right, mode, _| check.decide_rows(left, right, mode),
        )
        .decides(
            crate::rules::convert::Compared::BESIDE_OVER,
            &[crate::rules::convert::Compared::Over],
            "a type against a row type",
            |check, left, right, mode, _| check.decide_rows(left, right, mode),
        )
        .decides(
            &[crate::rules::convert::Compared::FunctionType],
            &[crate::rules::convert::Compared::FunctionType],
            "two function types",
            |check, left, right, mode, fit| {
                let (Value::FunctionType(left), Value::FunctionType(right)) = (left, right) else {
                    return Err(Wrong::Malformed);
                };
                check
                    .compare_binders(left, right, mode, fit)
                    .map(Next::Answer)
            },
        )
        .decides(
            &[crate::rules::convert::Compared::Function],
            &[crate::rules::convert::Compared::Function],
            "two functions",
            |check, left, right, mode, _| {
                let (Value::Function(left), Value::Function(right)) = (left, right) else {
                    return Err(Wrong::Malformed);
                };
                check.compare_functions(left, right, mode).map(Next::Answer)
            },
        )
        .types(
            Tag::FunctionType,
            "a function type",
            |check, term, environment| check.door().infer_function_type(term, environment, None),
        )
        .checks(
            Tag::Function,
            "a function",
            Wrong::FunctionUnexpected,
            |check, term, environment, expected| {
                check.door().check_function(term, environment, expected)
            },
        )
        .types(Tag::Application, "a call", |check, term, environment| {
            check.door().infer_application(term, environment)
        });
}

impl<'s, R: Run<'s>> Door<'_, 's, R> {
    /// The rule of a function type over a finished term. The kind the
    /// term holds is stated: whoever wrote the term found it where the
    /// source wrote none, and a type written back keeps the kind it had
    /// before its parameters were given, which the rule would no longer
    /// find. `builds` says the term is the type of a constructor, with
    /// how many binders of its former it starts with.
    pub(crate) fn infer_function_type(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        self.infer_function_type_levels(term, environment, builds)
            .map(|(typed, _)| typed)
    }

    /// The rule of a function type over a finished term, with the level
    /// of the sort of each binder.
    pub(crate) fn infer_function_type_levels(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
    ) -> Rule<'s, (Typed<R::Unknown>, Vec<Found>), R> {
        let Form::FunctionType {
            kind,
            binders,
            result,
        } = self.form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        // A finished term states its kind.
        let Kinded::Is(kind) = kind else {
            return Err(Wrong::Malformed.into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let count = binders.len();
        let (typed, _, levels) = self.function_type_levels(
            Self::read_node(term, environment),
            count,
            Some(kind),
            builds,
            |check, position, inside| check.binder(binders[position], inside),
            |check, position, inside, asked| check.default(binders[position], inside, asked),
            |_, _, _| {},
            |check, inside| check.infer(result, inside),
        )?;
        Ok((typed, levels))
    }

    /// The type of a call of a finished term.
    #[inline(never)]
    fn infer_application(
        &mut self,
        term: Term,
        environment: Environment,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Application {
            function,
            arguments,
        } = self.form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let arguments: Vec<Term> = arguments.iter().collect();
        let subject = self.subject();
        let function = self.infer(function, environment)?;
        self.call(
            Self::read_node(term, environment),
            function,
            &subject,
            arguments.len(),
            |check, parameter| {
                check.check(
                    arguments[parameter.position],
                    environment,
                    parameter.expected.type_(),
                )
            },
        )
    }

    /// A function of a finished term against the type expected of it,
    /// apart from `check` as the forms of `infer_form` are from it.
    #[inline(never)]
    fn check_function(
        &mut self,
        term: Term,
        environment: Environment,
        expected: Value<R::Unknown>,
    ) -> Rule<'s, Typed<R::Unknown>, R> {
        let Form::Function {
            kind,
            binders,
            body,
        } = self.form(term)
        else {
            return Err(Wrong::Malformed.into());
        };
        let Kinded::Is(kind) = kind else {
            return Err(Wrong::Malformed.into());
        };
        let binders: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let count = binders.len();
        let expected = self.expected(expected);
        self.function(
            Self::read_node(term, environment),
            expected,
            Some(kind),
            count,
            |check, position, inside, _| {
                let part = check.binder(binders[position], inside)?;
                let asked = check.value(&part.type_)?;
                let asked = check.expected(asked);
                let default = check.default(binders[position], inside, asked)?;
                Ok(Binds::Written { part, default })
            },
            |_, _, _, _| {},
            |check, inside, asked| check.check(body, inside, asked.type_()),
        )
    }

    /// The rule of a call: the type of the function is a function type of
    /// `count` binders, each argument has the type of its binder under the
    /// arguments before it, and the call has the result type under them
    /// all. `function` is the function, which the driver walked as
    /// `subject`. `argument` is given each binder as a `Parameter` and
    /// answers the value of the argument once it has the type of the
    /// binder. Every argument is answered: a driver that reads a source
    /// which leaves a binder out answers what it found for it, or the
    /// default the parameter carries.
    ///
    /// Each argument stands where its binder holds it: erased for a
    /// binder held `ghost` and for every binder of an erased function,
    /// and copied for one held `free`. A call of a function, not of a
    /// constructor or of a former, has a verdict (`action.rs`): one that
    /// is no term stands in no erased position, and gives a new value,
    /// which a statement names (rule 6 of Rules). So the function and
    /// each argument hold no such call themselves.
    ///
    /// # Errors
    ///
    /// `NotAFunction`, `ArgumentCount`, `NewValueInsideExpression`, the
    /// unknown the function type waits on, and what `argument` refuses.
    pub fn call<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        function: Typed<R::Unknown>,
        subject: &Subject,
        count: usize,
        argument: impl FnMut(&mut Check<'s, R>, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        // The call stands where it begins, not where its arguments end.
        let place = self.place();
        let holding = self.take_passing(&function).map_err(refusal)?;
        let function_type = function.type_();
        let called = self.value(&function).map_err(refusal)?;
        let (telescope, in_cycle, builds) = self.callee(called, function_type, subject, count)?;
        let (result, arguments, held) = match builds {
            Some(builds) => self.call_that_builds(telescope, builds, argument)?,
            None => self.call_of_function(
                place,
                (called, function_type),
                telescope,
                in_cycle,
                argument,
            )?,
        };
        let function = self.here(&function);
        let holding = match builds {
            Some(Builds::Constructor { parameters }) => Self::built_holds(
                held.into_iter()
                    .zip(0u32..)
                    .filter(|(_, position)| *position >= parameters)
                    .map(|(holding, position)| (position - parameters, holding)),
            ),
            _ => self.call_holds(holding).map_err(refusal)?,
        };
        let arguments: Vec<Term> = arguments.iter().map(|part| self.here(part)).collect();
        let typed = self.typed(node, result, holding, |builder| {
            builder.application(function, &arguments)
        });
        Ok(typed)
    }

    /// The rule of a call of what is no constructor and no former, from
    /// its arguments on: the verdict of the call, and what each binder
    /// that may hold a code address is given. It stands apart from `call`
    /// so that building a value, which nests once for each level of a
    /// term, holds none of its locals.
    #[inline(never)]
    fn call_of_function<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        place: R::Place,
        (function, function_type): (Value<R::Unknown>, Value<R::Unknown>),
        mut telescope: Telescope,
        in_cycle: Option<usize>,
        mut argument: impl FnMut(&mut Check<'s, R>, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Called<R::Unknown>, E> {
        let kind = self.telescope_kind(&telescope)?;
        let erased = kind == Kind::Erased;
        let mut members = Vec::new();
        let (mut verdict, runs_action) =
            self.callee_verdict(function, function_type, kind, &mut members)?;
        // A key is called through as a binder its type calls through is:
        // each copy is given a known function (`language/values.md`,
        // Keys).
        let called = if erased {
            Vec::new()
        } else {
            let mut called = self.called_through(telescope.closure()).map_err(refusal)?;
            called.extend(self.keys(&telescope).map_err(refusal)?);
            called
        };
        let mut given = Vec::new();
        // `end_cell` takes the mark of its cell at its binder of a
        // `Frame`.
        let marked = self.mark_binder(function, &telescope).map_err(refusal)?;
        self.frame_binder_is(marked);
        let to = if kind == Kind::Tracked {
            Given::TrackedBinder
        } else {
            Given::Binder
        };
        let (parts, held) = self.fill(
            &mut telescope,
            (erased, None),
            to,
            &mut argument,
            &mut |check, position, mark, type_, value| {
                if erased {
                    return Ok(());
                }
                // An argument for a binder in the program that may hold a
                // code address is closed, and holds no action.
                match check.held(mark, type_, Held::Linear) {
                    Ok(Held::Ghost | Held::Tracked) => return Ok(()),
                    Ok(_) | Err(Refusal::Stuck(_)) => {}
                    Err(wrong) => return Err(wrong),
                }
                if !check.holds_code(type_)? {
                    return Ok(());
                }
                // An argument not known yet, as an instance the end of
                // its statement fills, is asked where it is known.
                if called.contains(&(position as u32)) {
                    let forced = check.state.force(&check.run, value)?;
                    if check.state.flexible(forced).is_some() {
                        check.oblige(Obligation::CalledThrough { value })?;
                        return Ok(());
                    }
                }
                let before = given.len();
                let known = check.known(value, &mut given)?;
                if called.contains(&(position as u32)) {
                    // A binder the type calls through is given a function
                    // that may stand in a type.
                    match known {
                        Verdict::Term => {}
                        Verdict::Undecided => {
                            for member in given.split_off(before) {
                                check.lean_here(member);
                            }
                        }
                        Verdict::NoTerm => check.called_through_not_known(),
                    }
                    return Ok(());
                }
                verdict = verdict.max(known);
                Ok(())
            },
        )?;
        members.append(&mut given);
        // What a binder the type calls through is given ends: the type
        // runs it (`language/theory.md`, rule 6 of Rules).
        for position in &called {
            if parts
                .get(*position as usize)
                .is_some_and(|part| part.holding().is_some())
            {
                self.called_through_may_not_end();
            }
        }
        let instruction = self.instruction(function, &telescope).map_err(refusal)?;
        let callee = self.force(function).map_err(refusal)?;
        let runs = kind == Kind::Runs && !self.jumps_to(callee);
        self.called(
            place,
            kind,
            verdict,
            &members,
            (runs_action, runs),
            instruction,
        );
        self.held_in_hand(function, &telescope).map_err(refusal)?;
        let result = self.call_result(function, &telescope)?;
        // A call compiled here of a function with instance binders may
        // demand a copy, which the replay reads once its arguments are
        // known.
        if kind == Kind::Runs
            && self.compiled_here()
            && self
                .chooses_at_compile_time(telescope.closure())
                .map_err(E::from)?
        {
            let arguments = self.given(&telescope);
            self.copy_called(function, arguments);
        }
        if let Some(mention) = in_cycle {
            let arguments = self.given(&telescope);
            let instances = match kind == Kind::Runs && self.compiled_here() {
                true => self
                    .instance_arguments(function_type, arguments)
                    .map_err(refusal)?,
                false => Box::default(),
            };
            self.called_in_cycle(mention, arguments, instances)
                .map_err(refusal)?;
        }
        let callee = self.force(function).map_err(refusal)?;
        let arguments = self.given(&telescope);
        self.join_called(callee, arguments).map_err(refusal)?;
        if let Value::Local(local) = callee
            && let crate::rules::value::Origin::Join { .. } = self.origin_of(local)
        {
            self.join_point_called(local);
        }
        Ok((result, parts, held))
    }

    /// The type of a call of `function` whose binders `telescope` was
    /// given: its result, or what a rule of an extension types the call
    /// at (`extension.rs`, `call_type`). The rule of a call and whoever
    /// reads the type of a call that waits (`type_of_waiting`) read it
    /// here.
    ///
    /// # Errors
    ///
    /// What the rule of the extension refuses.
    pub(crate) fn call_result(
        &mut self,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        match self.call_type_by_name(function, telescope)? {
            Some(type_) => Ok(type_),
            None => Ok(self.result(telescope)?),
        }
    }

    /// The rule of a function: the type expected is a function type of its
    /// kind and of `count` binders; each binder has the mark and the type
    /// of the binder of that type, under one variable for both; the body
    /// has the result type under them all. `binder` is given a position,
    /// the environment of the binders before it, the mark and the type
    /// expected and the variable, and answers the mark and the type of the binder;
    /// `body` is given the environment of the binders and the result type.
    ///
    /// Each binder holds its value as its mark and the class of its type
    /// say, and one that is used once is used exactly once on every path
    /// of the body, whose value is the result. An erased function counts
    /// nothing.
    ///
    /// # Errors
    ///
    /// `FunctionUnexpected`, `Kind`, `BinderCount`, `Mark`, `Mismatch`,
    /// the unknown a comparison waits on, and what the parts refuse.
    #[expect(clippy::too_many_arguments, reason = "the parts of a function")]
    pub fn function<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        stated: Option<Kind>,
        count: usize,
        mut binder: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Binds<R::Unknown>, E>,
        entered: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(
            &mut Check<'s, R>,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.function_over(
            node,
            expected,
            stated,
            count,
            &mut |check, position, inside, asked, (mark, constant)| match binder(
                check, position, inside, asked,
            )? {
                Binds::Stated { name } => {
                    let type_ = check
                        .stated(node, asked.type_(), Value::sort(None), |_| None)
                        .map_err(E::from)?;
                    Ok(Binder {
                        type_,
                        name,
                        mark,
                        constant,
                        default: Default::Written,
                    })
                }
                Binds::Written { part, default } => {
                    check.take(&part.type_).map_err(refusal)?;
                    check.is_sort(part.type_.type_())?;
                    let found = check.value(&part.type_).map_err(refusal)?;
                    let given = match default {
                        DefaultPart::Written => Default::Written,
                        DefaultPart::Found => Default::Found,
                        DefaultPart::Given(given) => {
                            let at = check.expected(found);
                            check.part_at::<E>(&given, at)?;
                            Default::Given(check.here(&given))
                        }
                    };
                    check.fits(found, asked.type_())?;
                    match check.marks_one(part.mark, mark, found).map_err(refusal)? {
                        Conversion::Equal => {}
                        Conversion::Different(_) => return Err(refusal(Wrong::Mark)),
                        Conversion::Stuck(unknown) => return Err(Refusal::Stuck(unknown).into()),
                    }
                    Ok(Binder {
                        type_: check.here(&part.type_),
                        name: part.name,
                        mark,
                        constant: part.constant,
                        default: given,
                    })
                }
            },
            entered,
            body,
        )
    }

    /// The rule of a function type: each binder's type is a type, under
    /// variables for the binders before it, and so is the result under
    /// them all. `binder` is given a position and the environment of the
    /// binders before it, and answers the type of the binder's type and
    /// the binder's type; `default` is given the same and the binder's
    /// type, and answers what the binder writes for a call that leaves it
    /// out, once a default it gives has that type; `bound` is told the
    /// variable made for a binder; `result` answers the type of the
    /// result, and the result.
    ///
    /// A default stands on a binder that does not run, or on any binder
    /// of an erased function, and a token takes `= _` alone
    /// (`language/syntax.md`, Defaults). `builds` says the binders are
    /// those of a constructor, the given number of them the binders of
    /// its former and the rest its fields: its type says nothing of a
    /// call, a default on a binder of the former is the former's, an
    /// erased callee, and a default on a field is judged by the class of
    /// the type it builds, an erased callee where that is `ghost`.
    ///
    /// The answer is the type of the function type, a sort, and its kind:
    /// the one `stated`, or, where none is, erased where the result is a
    /// type or is `ghost` with no binder declared of a type known to be
    /// used once, and one that runs otherwise
    /// (`language/theory.md`, Three kinds of function).
    ///
    /// # Errors
    ///
    /// `NotAType`, the unknown a type waits on, and what the parts refuse.
    #[expect(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "the parts of a function type, and the type with its kind"
    )]
    pub fn function_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        stated: Option<Kind>,
        builds: Option<usize>,
        binder: impl FnMut(&mut Check<'s, R>, usize, Environment) -> Result<BinderPart<R::Unknown>, E>
        + Send,
        default: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        bound: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>),
        result: impl FnOnce(&mut Check<'s, R>, Environment) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<(Typed<R::Unknown>, Kinded<R::Unknown>), E> {
        self.function_type_levels(node, count, stated, builds, binder, default, bound, result)
            .map(|(typed, kind, _)| (typed, kind))
    }

    /// The rule of a function against the function type its signature
    /// writes, which a rule typed: its binders are those of the type, read
    /// off the term the rule wrote. A function is of the kind of the type
    /// its signature writes.
    ///
    /// # Errors
    ///
    /// `Misplaced` where a name was bound in front since the type was
    /// written, and what the rule of a function refuses.
    pub fn function_of<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        type_: &Typed<R::Unknown>,
        count: usize,
        entered: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(
            &mut Check<'s, R>,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        if type_.depth() != self.depth_written() {
            return Err(refusal(Wrong::Misplaced));
        }
        let Form::FunctionType { binders, .. } = self.form(type_.term()) else {
            return Err(refusal(Wrong::Malformed));
        };
        let written: Vec<Binder> = (0..binders.len()).map(|at| binders.get(at)).collect();
        let expected = self.value(type_).map_err(refusal)?;
        let expected = self.expected(expected);
        self.function_over(
            node,
            expected,
            None,
            count,
            &mut |_, position, _, _, (mark, _)| {
                let binder = *written
                    .get(position)
                    .ok_or(refusal::<_, E>(Wrong::BinderCount))?;
                if binder.mark != mark {
                    return Err(refusal(Wrong::Mark));
                }
                Ok(binder)
            },
            entered,
            body,
        )
    }

    /// The rule of a function, from what each binder writes on. Each
    /// binder holds its value as its mark and the class of its type say,
    /// and the function writes its node and states what it ran.
    #[expect(
        clippy::too_many_arguments,
        clippy::type_complexity,
        reason = "the parts of a function"
    )]
    fn function_over<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        stated: Option<Kind>,
        count: usize,
        binder: &mut dyn FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
            (Option<Class>, bool),
        ) -> Result<Binder, E>,
        mut entered: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(
            &mut Check<'s, R>,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        let environment = self.environment_of(node);
        let mut telescope = self.telescope_or(expected.type_(), Wrong::FunctionUnexpected)?;
        // A function that states a kind is of the kind of its type. One
        // that states none takes it, and where it is not found yet the
        // body is walked as one that runs, the kind is logged as it
        // stands, and the replay reads it: the result the kind waits on
        // may be what the body gives.
        let kind = match (stated, telescope.kind()) {
            (Some(stated), _) => {
                if self.telescope_kind(&telescope)? != stated {
                    return Err(refusal(Wrong::Kind));
                }
                Kinded::Is(stated)
            }
            (None, Some(kind)) => Kinded::Is(kind),
            (None, None) => {
                let closure = self.closure_of(&telescope);
                // The rule logs the kind as it stands: the replay reads
                // one that waits.
                match self.kind_read(closure) {
                    Ok(kind) => Kinded::Is(kind),
                    Err(Refusal::Stuck(unknown)) => Kinded::Waits(unknown),
                    Err(Refusal::Wrong(wrong)) => return Err(refusal(wrong)),
                }
            }
        };
        if (telescope.count() - telescope.given()) as usize != count {
            return Err(refusal(Wrong::BinderCount));
        }
        let frame = self.frame(environment, count);
        let start = self.frame_start(frame);
        let inside = |visible: usize| Environment::of(environment, frame, visible as u32);
        // A function with a key is the whole value of a definition, which
        // is compiled once for each value of its keys.
        let whole_value = self.at_value_of_definition();
        let called = self.called_through(telescope.closure()).map_err(refusal)?;
        let of_caller = self.function_of_caller();
        let framed = match of_caller {
            Some(true) => crate::rules::count::Framed::Loop,
            _ => crate::rules::count::Framed::Function,
        };
        let begun = self.function_begins(kind, framed);
        if kind == Kinded::Is(Kind::Erased) {
            self.enter_erased();
        }
        let mut written = Vec::with_capacity(count);
        let walked = (|| {
            for position in 0..count {
                let expected = self.next_binder(&telescope).map_err(refusal)?;
                let mark = expected.mark;
                let asked = self.parameter(&telescope).map_err(refusal)?;
                let local = self.local(asked);
                self.give(&mut telescope, local).map_err(refusal)?;
                self.stands_in(node, inside(position));
                self.enter_type();
                let asked_at = self.expected(asked);
                let written_binder = self.driven(|check| {
                    binder(
                        check,
                        position,
                        inside(position),
                        asked_at,
                        (mark, expected.constant),
                    )
                });
                self.leave();
                let written_binder = written_binder?;
                // A constant a loop writes is a binder of its join point:
                // a write on a path the checker does not decide.
                if expected.constant && of_caller == Some(true) {
                    return Err(refusal(Wrong::Fault(
                        crate::rules::count::FaultKind::UndecidedPath,
                    )));
                }
                // What is chosen at compile time belongs to a definition:
                // a key, or a binder whose type is a sort or a family of
                // types, of a function value that runs is LUS2018.
                let chosen = !whole_value
                    && of_caller.is_none()
                    && kind == Kinded::Is(Kind::Runs)
                    && self.chosen_at_compile_time(asked).map_err(refusal)?;
                if written_binder.constant != expected.constant
                    || (expected.constant && !whole_value)
                    || chosen
                {
                    return Err(refusal(Wrong::KeyOutOfPlace));
                }
                written.push((self.bind_written(node), written_binder));
                self.give_slot(start + position as u32, local);
                // A binder of a function the checker runs is a constant.
                let constant = expected.constant
                    || kind == Kinded::Is(Kind::Checked)
                    || (kind != Kinded::Is(Kind::Erased)
                        && self.chosen_at_compile_time(asked).map_err(refusal)?);
                if constant {
                    self.bound_constant(local);
                } else {
                    self.bound(local, mark, None, 0);
                }
                if of_caller.is_some() {
                    self.parameter_of_caller(local);
                }
                if let (true, Value::Local(local)) = (called.contains(&(position as u32)), local) {
                    self.calls_through(local);
                }
                self.driven(|check| entered(check, position, local, mark));
            }
            self.stands_in(node, inside(count));
            let result = self.result(&telescope).map_err(refusal)?;
            self.lambda_result(result);
            let mark = self.positions_entered();
            self.enter_result(result);
            // The result of the function that is the value of a
            // definition holds what its value holds.
            if whole_value {
                self.hold_here(mark);
            }
            let asked = self.expected(result);
            let walked = self
                .driven(|check| body(check, inside(count), asked))
                .and_then(|body| {
                    self.part_at::<E>(&body, asked)?;
                    Ok(body)
                });
            self.value_ends_path(result);
            self.leave();
            walked
        })();
        if kind == Kinded::Is(Kind::Erased) {
            self.leave();
        }
        self.stands_in(node, environment);
        let ran = self.function_ends(kind, begun);
        let body = walked?;
        let body = self.here(&body);
        let written_kind = <R::Writing as Writing>::kind(kind);
        let typed = self.typed(node, expected.type_(), None, |builder| {
            builder.function(written_kind, &written_binders(&written), body)
        });
        self.function_ran(typed.term(), ran);
        Ok(typed)
    }

    /// The rule of a function type, which answers too the level of the
    /// sort of each binder: the rule of a constructor reads those of its
    /// fields.
    #[expect(clippy::too_many_arguments, reason = "the parts of a function type")]
    pub(crate) fn function_type_levels<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        stated: Option<Kind>,
        builds: Option<usize>,
        mut binder: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
        ) -> Result<BinderPart<R::Unknown>, E>
        + Send,
        mut default: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        mut bound: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>),
        result: impl FnOnce(&mut Check<'s, R>, Environment) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<FunctionTyped<R::Unknown>, E> {
        let environment = self.environment_of(node);
        let mut binders = Vec::with_capacity(count);
        let mut defaults = Vec::new();
        let mut levels = Vec::with_capacity(count);
        let mut written = Vec::with_capacity(count);
        self.enter_type();
        let ghost = stated == Some(Kind::Erased);
        // The binders of the declared type of a member in work are the
        // parameters the calls in it are read against.
        let of_signature = self.signature_of_caller();
        // A function written inside the declared type is not the body.
        let held = of_signature && self.hold_body();
        let mut bound = |check: &mut Check<'s, R>, position: usize, local: Value<R::Unknown>| {
            if of_signature {
                check.parameter_of_caller(local);
            }
            bound(check, position, local);
        };
        let typed = self
            .binders(
                node,
                environment,
                count,
                (ghost, builds.is_none()),
                &mut binder,
                &mut default,
                &mut bound,
                &mut binders,
                &mut defaults,
                &mut levels,
                &mut written,
            )
            .and_then(|inside| {
                let result = self.driven(|check| result(check, inside))?;
                self.take(&result).map_err(refusal)?;
                Ok(result)
            });
        self.leave();
        self.body_awaited_again(held);
        self.stands_in(node, environment);
        let result = typed?;
        let result_level = self.is_sort(result.type_())?;
        let result_value = self.value(&result).map_err(refusal)?;
        let typed_binders = binders.clone();
        let kind = match stated {
            Some(kind) => Kinded::Is(kind),
            None => self.kind_of(binders, result_value)?,
        };
        // A function type with what is chosen at compile time has no
        // value in the program: a binder in the program that is no key,
        // and the result, hold none of it, at any depth
        // (`language/values.md`, What is chosen at compile time). A field
        // of a `type` may: a value of the `type` is then a key or held
        // `ghost`.
        if builds.is_none() && kind == Kinded::Is(Kind::Runs) {
            let parts = typed_binders
                .into_iter()
                .enumerate()
                .filter(|(position, _)| !written[*position].1.constant)
                .map(|(_, part)| part)
                .chain([(None, result_value)]);
            for (mark, type_) in parts {
                self.oblige(Obligation::Unchosen { mark, type_ })
                    .map_err(refusal)?;
            }
        }
        // Only a default asks whether the function runs.
        let runs = !defaults.is_empty() && self.kind_value(kind)? != Kind::Erased;
        for (position, mark, type_, given) in defaults {
            let owed = match builds {
                // A binder of the former, an erased callee.
                Some(former) if position < former => continue,
                Some(_) => Obligation::DefaultedField {
                    result: result_value,
                    mark,
                    type_,
                    given,
                },
                None if runs => Obligation::Defaulted { mark, type_, given },
                None => continue,
            };
            self.oblige(owed).map_err(refusal)?;
        }
        // A function type stands at the `max` of the levels of its parts.
        let mut parts = levels.clone();
        parts.push(result_level);
        let level = self.highest(&parts);
        let result = self.here(&result);
        let written_kind = <R::Writing as Writing>::kind(kind);
        let typed = self.typed(node, Value::Sort(None, level), None, |builder| {
            builder.function_type(written_kind, &written_binders(&written), result)
        });
        Ok((typed, kind, levels))
    }
}

/// What whoever drives the rules calls: each hands the rule of the
/// construct its door, and does nothing else.
impl<'s, R: Run<'s>> Check<'s, R> {
    /// `Door::call`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub fn call<E: From<Refusal<R::Unknown>>, A: Into<Argument<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        function: Typed<R::Unknown>,
        subject: &Subject,
        count: usize,
        argument: impl FnMut(&mut Check<'s, R>, Parameter<R::Unknown>) -> Result<A, E> + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.door().call(node, function, subject, count, argument)
    }

    /// `Door::call_result`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub(crate) fn call_result(
        &mut self,
        function: Value<R::Unknown>,
        telescope: &Telescope,
    ) -> Rule<'s, Value<R::Unknown>, R> {
        self.door().call_result(function, telescope)
    }

    /// `Door::function_type`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub fn function_type<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        count: usize,
        stated: Option<Kind>,
        builds: Option<usize>,
        binder: impl FnMut(&mut Check<'s, R>, usize, Environment) -> Result<BinderPart<R::Unknown>, E>
        + Send,
        default: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<DefaultPart<R::Unknown>, E>,
        bound: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>),
        result: impl FnOnce(&mut Check<'s, R>, Environment) -> Result<Typed<R::Unknown>, E> + Send,
    ) -> Result<(Typed<R::Unknown>, Kinded<R::Unknown>), E> {
        self.door()
            .function_type(node, count, stated, builds, binder, default, bound, result)
    }

    /// `Door::function`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub fn function<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        expected: Expected<R::Unknown>,
        stated: Option<Kind>,
        count: usize,
        binder: impl FnMut(
            &mut Check<'s, R>,
            usize,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Binds<R::Unknown>, E>,
        entered: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(
            &mut Check<'s, R>,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.door()
            .function(node, expected, stated, count, binder, entered, body)
    }

    /// `Door::function_of`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub fn function_of<E: From<Refusal<R::Unknown>>>(
        &mut self,
        node: Over<'s, R>,
        type_: &Typed<R::Unknown>,
        count: usize,
        entered: impl FnMut(&mut Check<'s, R>, usize, Value<R::Unknown>, Option<Class>),
        body: impl FnOnce(
            &mut Check<'s, R>,
            Environment,
            Expected<R::Unknown>,
        ) -> Result<Typed<R::Unknown>, E>
        + Send,
    ) -> Result<Typed<R::Unknown>, E> {
        self.door().function_of(node, type_, count, entered, body)
    }

    /// `Door::infer_function_type_levels`.
    #[allow(
        clippy::too_many_arguments,
        clippy::type_complexity,
        clippy::missing_errors_doc
    )]
    pub(crate) fn infer_function_type_levels(
        &mut self,
        term: Term,
        environment: Environment,
        builds: Option<usize>,
    ) -> Rule<'s, (Typed<R::Unknown>, Vec<Found>), R> {
        self.door()
            .infer_function_type_levels(term, environment, builds)
    }
}
