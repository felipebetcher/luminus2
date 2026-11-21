# Fewer levels in start form (`convert_evaluate.py --forms forms_start.py
# forms_merged_start.py`): the levels `forms_merged.py` merges, merged in
# start form. Each exit of a merged level runs its end (the value kept,
# the resume point's record): the plain exits call it, and each coroutine
# calls it last. `branch_value` keeps the start form's forward, which
# pushes nothing.

import re

EXTRA = '''
/// The start of a resume point (`waiting.rs`) where `record`: what the
/// frame taken up hands back (`Err`), or the mark of the call.
fn point_start<T: Recorded>(resume: Resume, record: bool) -> Result<Option<Mark>, Result<T, Wrong>> {
    if !record || !RECORDS {
        return Ok(None);
    }
    if let Some((gave, _)) = resume.work().handed_back() {
        return Err(gave.map(T::taken));
    }
    Ok(Some(resume.work().mark()))
}

/// The end of a resume point started at `mark`: what the call gave
/// recorded, or its frame noted where it stopped.
fn point_end<T: Recorded>(
    resume: Resume,
    mark: Option<Mark>,
    call: impl FnOnce() -> Call,
    result: Result<T, Wrong>,
) -> Result<T, Wrong> {
    if let Some(mark) = mark {
        match result {
            Err(Wrong::Stopped) => resume.work().stopped_in(mark, call()),
            result => resume.work().ended(mark, result.map(Recorded::given), &[]),
        }
    }
    result
}
'''

FORMS = {}

FORMS["evaluate"] = '''
    /// The value of `term`, read in `source` under `instance` and
    /// `environment`.
    pub fn evaluate(
        self,
        work: &mut Work<'_>,
        source: Source,
        instance: Instance,
        environment: Environment,
        term: Term,
    ) -> Result<Value, Wrong> {
        let closure = Closure {
            source,
            instance,
            term,
            environment,
        };
        work.nested(|work| pausable::run_start(work, |resume| self.evaluate_start(resume, closure, true)))
    }

    /// The value of `closure`: a resume point where `record`
    /// (`waiting.rs`), kept by all it read where it is kept, and the
    /// value of its form.
    pub(crate) fn evaluate_start(self, resume: Resume, closure: Closure, record: bool) -> Start<Result<Value, Wrong>> {
        let mark = match point_start::<Value>(resume, record) {
            Ok(mark) => mark,
            Err(gave) => return Start::Done(gave),
        };
        // A value is kept where computing it ended, with the answers it
        // read; read from where it is kept, it reads them again
        // (`waiting.rs`).
        let key = self.kept(closure);
        let store = self.store();
        let read_mark = resume.work().read_mark();
        // The end of the level, on each of its exits.
        let end = move |resume: Resume, value: Result<Value, Wrong>| {
            let result = match (value, key) {
                (Ok(value), Some(key)) => {
                    let kept = Kept {
                        value,
                        reads: resume.work().reads_since(store, read_mark),
                    };
                    store.evaluations.fill(key, kept);
                    self.read_again(resume.work(), kept.reads).map(|()| value)
                }
                (value, _) => value,
            };
            point_end(
                resume,
                mark,
                || Call::Evaluated {
                    closure,
                    read: self.under(()),
                },
                result,
            )
        };
        if let Some(key) = key
            && let Some(kept) = store.evaluations.get(&key)
        {
            let result = self.read_again(resume.work(), kept.reads).map(|()| kept.value);
            return Start::Done(point_end(
                resume,
                mark,
                || Call::Evaluated {
                    closure,
                    read: self.under(()),
                },
                result,
            ));
        }
        let Closure {
            source,
            instance,
            term,
            environment,
        } = closure;
        let block = self.world.source(source);
        let value: Result<Value, Wrong> = 'level: {
            tri!('level, resume.work().step());
            Ok(match block.form(term) {
                Form::Variable(index) => {
                    tri!('level, store.lookup(environment, index).ok_or(Wrong::Malformed))
                }
                Form::Mention(target, site) => {
                    let (global, instance) = self.global(source, instance, target, site);
                    tri!('level, self.mention(global, instance))
                }
                Form::Sort(class, site) => {
                    let level = match site {
                        None => store.lowest(),
                        Some(site) => {
                            tri!('level, self.sort_level(resume.work(), source, instance, site))
                        }
                    };
                    store.value(Node::Sort { class, level })
                }
                Form::FunctionType { kind, .. } => store.value(Node::FunctionType {
                    kind: tri!('level, known_kind(kind)),
                    closure,
                }),
                Form::Function { kind, .. } => store.value(Node::Function {
                    kind: tri!('level, known_kind(kind)),
                    closure,
                }),
                Form::Application {
                    function,
                    arguments,
                } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let function = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: function, ..closure }, true))
                                );
                                let mut values = Vec::with_capacity(arguments.len());
                                for argument in arguments.iter() {
                                    let value = tri!(
                                        'arm,
                                        wait!(resume, self.evaluate_start(resume, Closure { term: argument, ..closure }, true))
                                    );
                                    values.push(value);
                                }
                                wait!(resume, self.apply_start(resume, function, Slice::of(&values)))
                            };
                            end(resume, value)
                        },
                    );
                }
                Form::TupleType { .. } => store.value(Node::TupleType(closure)),
                Form::Tuple { fields } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let mut values = Vec::with_capacity(fields.len());
                                for field in fields.iter() {
                                    let value = tri!(
                                        'arm,
                                        wait!(resume, self.evaluate_start(resume, Closure { term: field, ..closure }, true))
                                    );
                                    values.push(value);
                                }
                                Ok(store.value(Node::Tuple(store.values(&values))))
                            };
                            end(resume, value)
                        },
                    );
                }
                Form::Projection { value, field } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let value = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: value, ..closure }, true))
                                );
                                wait!(resume, self.project_start(resume, value, field))
                            };
                            end(resume, value)
                        },
                    );
                }
                Form::Match { scrutinee, .. } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let scrutinee = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: scrutinee, ..closure }, true))
                                );
                                wait!(resume, self.match_value_start(resume, scrutinee, closure))
                            };
                            end(resume, value)
                        },
                    );
                }
                Form::Sequence { statements, .. } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value = wait!(
                                resume,
                                self.sequence_from_start(resume, closure, (statements.start().word(), 0), None)
                            );
                            end(resume, value)
                        },
                    );
                }
                Form::Number { .. } | Form::Offset { .. } | Form::List { .. } => {
                    tri!('level, self.literal(resume.work(), closure))
                }
                // A proof nothing opens, of its goal, which is closed
                // (`features/decided.rs`).
                Form::Decided { goal, .. } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let goal = Closure {
                                term: goal,
                                environment: Environment::EMPTY,
                                ..closure
                            };
                            let value = wait!(resume, self.evaluate_start(resume, goal, true))
                                .map(|proposition| store.value(Node::Proof { proposition }));
                            end(resume, value)
                        },
                    );
                }
                Form::Cast {
                    from, to, value, ..
                } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let from = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: from, ..closure }, true))
                                );
                                let to = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: to, ..closure }, true))
                                );
                                let value = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: value, ..closure }, true))
                                );
                                Ok(self.cast(from, to, value))
                            };
                            end(resume, value)
                        },
                    );
                }
                Form::Ap {
                    family,
                    left,
                    right,
                    ..
                } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let family = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: family, ..closure }, true))
                                );
                                let left = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: left, ..closure }, true))
                                );
                                let right = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: right, ..closure }, true))
                                );
                                Ok(store.value(Node::Ap {
                                    family,
                                    left,
                                    right,
                                }))
                            };
                            end(resume, value)
                        },
                    );
                }
                Form::Field { at, type_, field } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value: Result<Value, Wrong> = 'arm: {
                                let at = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: at, ..closure }, true))
                                );
                                let type_ = tri!(
                                    'arm,
                                    wait!(resume, self.evaluate_start(resume, Closure { term: type_, ..closure }, true))
                                );
                                wait!(resume, self.field_address_start(resume, at, type_, field))
                            };
                            end(resume, value)
                        },
                    );
                }
                Form::Array { .. } => tri!('level, self.array_value(resume.work(), closure)),
                // A list of cells seen as an array is the list.
                Form::Sized { cells, .. } => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Value, Wrong> {
                            let value = wait!(
                                resume,
                                self.evaluate_start(resume, Closure { term: cells, ..closure }, true)
                            );
                            end(resume, value)
                        },
                    );
                }
                // A move gives new tokens, which nothing opens.
                Form::Cut { .. } | Form::Mend { .. } => store.value(Node::Waits {
                    head: Head::Moved(closure),
                    spine: Spine::NONE,
                }),
                Form::Unknown { .. } => break 'level Err(Wrong::Unread(block.tag(term))),
            })
        };
        Start::Done(end(resume, value))
    }
'''

FORMS["evaluated"] = '''
    /// The value of `closure`: the level of a closure evaluated, as
    /// replay takes it up.
    pub(crate) fn evaluated(self, work: &mut Work<'_>, closure: Closure) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run_start(work, |resume| self.evaluate_start(resume, closure, false)))
    }
'''

FORMS["evaluate_form"] = ""

FORMS["weak_head"] = '''
    /// `value` with what waits at its head opened: each definition
    /// unfolded, as far as the clock lets it, and each variable a branch
    /// solved read as its solution.
    pub fn weak_head(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Ok(value);
        }
        work.nested(|work| pausable::run_start(work, |resume| self.weak_head_start(resume, value, true)))
    }

    /// The weak head of `value`: a resume point where `record`
    /// (`waiting.rs`), kept for the value and for each it opened to.
    pub(crate) fn weak_head_start(self, resume: Resume, value: Value, record: bool) -> Start<Result<Value, Wrong>> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Start::Done(Ok(value));
        }
        let mark = match point_start::<Value>(resume, record) {
            Ok(mark) => mark,
            Err(gave) => return Start::Done(gave),
        };
        let store = self.store();
        // The head is kept, for the value and for each it opened to, each
        // with the answers its own opening read (`waiting.rs`).
        let read_mark = resume.work().read_mark();
        let key = self.under(value);
        if let Some(kept) = store.heads.get(&key) {
            let result = self.read_again(resume.work(), kept.reads).map(|()| kept.value);
            return Start::Done(point_end(resume, mark, || Call::Opened(self.under(value)), result));
        }
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let result: Result<Value, Wrong> = 'level: {
                    let mut opened = vec![(value, read_mark)];
                    let mut at = value;
                    while let Some(next) = tri!('level, wait!(resume, self.open_start(resume, at, true))) {
                        at = next;
                        opened.push((at, resume.work().read_mark()));
                    }
                    for &(each, from) in &opened[1..] {
                        let reads = resume.work().reads_since(store, from);
                        let _ = store.heads.get_or_compute(self.under(each), &mut (), |_| {
                            Ok::<_, ()>(Kept { value: at, reads })
                        });
                    }
                    let kept = Kept {
                        value: at,
                        reads: resume.work().reads_since(store, read_mark),
                    };
                    store.heads.fill(key, kept);
                    self.read_again(resume.work(), kept.reads).map(|()| kept.value)
                };
                point_end(resume, mark, || Call::Opened(self.under(value)), result)
            },
        )
    }
'''

FORMS["opened"] = '''
    /// The weak head of `value`, which waits: the level of a head opened,
    /// as replay takes it up.
    pub(crate) fn opened(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run_start(work, |resume| self.weak_head_start(resume, value, false)))
    }
'''

FORMS["open"] = '''
    /// `value` with what waits at its head opened one step: a variable a
    /// branch solved read as its solution, a call the rules compute
    /// computed (`number_values.rs`, `declared.rs`), a definition
    /// unfolded as far as the clock lets it. None where its head opens no
    /// further.
    pub fn open(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        if !matches!(self.store().node(value), Node::Waits { .. }) {
            return Ok(None);
        }
        work.nested(|work| pausable::run_start(work, |resume| self.open_start(resume, value, true)))
    }

    /// `value` opened one step: a resume point where `record`
    /// (`waiting.rs`).
    fn open_start(self, resume: Resume, value: Value, record: bool) -> Start<Result<Option<Value>, Wrong>> {
        let store = self.store();
        let Node::Waits { head, spine } = store.node(value) else {
            return Start::Done(Ok(None));
        };
        let mark = match point_start::<Option<Value>>(resume, record) {
            Ok(mark) => mark,
            Err(gave) => return Start::Done(gave),
        };
        // The end of the level, on each of its exits.
        let end = move |resume: Resume, result: Result<Option<Value>, Wrong>| {
            point_end(resume, mark, || Call::Stepped(self.under(value)), result)
        };
        let result: Result<Option<Value>, Wrong> = 'level: {
            let opened = match head {
                Head::Variable(level) => match self.store().refined(self.refinements, level) {
                    Some(solution) => {
                        tri!('level, resume.work().step());
                        return pausable::begin(
                            resume,
                            #[coroutine]
                            move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                                let result =
                                    wait!(resume, self.eliminated_start(resume, solution, spine)).map(Some);
                                end(resume, result)
                            },
                        );
                    }
                    None => None,
                },
                Head::Global(global, instance) => {
                    match tri!(
                        'level,
                        resume
                            .work()
                            .nested(|work| self.computed(work, global, instance, spine))
                    ) {
                        Some(computed) => Some(computed),
                        None => tri!(
                            'level,
                            resume
                                .work()
                                .nested(|work| self.call_opened(work, global, instance, spine))
                        ),
                    }
                }
                Head::Cast(cast) => tri!(
                    'level,
                    resume.work().nested(|work| self.cast_opened(work, cast, spine))
                ),
                Head::Join(statement) => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                            let result: Result<Option<Value>, Wrong> = 'arm: {
                                let opened =
                                    tri!('arm, wait!(resume, self.join_opened_start(resume, statement, spine)));
                                let opened = match opened {
                                    Some(opened) => Some(opened),
                                    None => tri!(
                                        'arm,
                                        wait!(resume, self.match_by_type_start(resume, head, spine))
                                    ),
                                };
                                if opened.is_some() {
                                    tri!('arm, resume.work().step());
                                }
                                Ok(opened)
                            };
                            end(resume, result)
                        },
                    );
                }
                Head::Repeated(_) | Head::Moved(_) => None,
            };
            match opened {
                Some(opened) => {
                    tri!('level, resume.work().step());
                    Ok(Some(opened))
                }
                None => {
                    return pausable::begin(
                        resume,
                        #[coroutine]
                        move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                            let result: Result<Option<Value>, Wrong> = 'arm: {
                                let opened = tri!(
                                    'arm,
                                    wait!(resume, self.match_by_type_start(resume, head, spine))
                                );
                                if opened.is_some() {
                                    tri!('arm, resume.work().step());
                                }
                                Ok(opened)
                            };
                            end(resume, result)
                        },
                    );
                }
            }
        };
        Start::Done(end(resume, result))
    }
'''

FORMS["stepped"] = '''
    /// `value`, which waits, opened one step: the level of a head opened
    /// one step, as replay takes it up.
    pub(crate) fn stepped(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        work.nested(|work| pausable::run_start(work, |resume| self.open_start(resume, value, false)))
    }
'''

# The callers of the levels merged call the merged ones.
def merged_calls(text):
    text = re.sub(
        r"self\.evaluate_start\(\s*resume,\s*([^()]*?),\s*([^()]*?),\s*([^()]*?),\s*([^()]*?)\s*\)",
        lambda m: "self.evaluate_start(resume, Closure { source: %s, instance: %s, environment: %s, term: %s }, true)"
        % (m.group(1), m.group(2), m.group(3), m.group(4)),
        text,
    )
    text = re.sub(r"self\.weak_head_start\(\s*resume,\s*([^()]*?)\)", r"self.weak_head_start(resume, \1, true)", text)
    return text

for name in list(NEW):
    if name not in FORMS:
        NEW[name] = merged_calls(NEW[name])
