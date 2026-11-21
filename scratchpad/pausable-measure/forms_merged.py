# Fewer levels, in coroutine form (`convert_evaluate.py --forms
# forms_merged.py`): a level that only forwards to the next, or wraps it,
# is merged into it, so a call is one frame.
#
# - `evaluate` (a resume point), `evaluated` (the value kept by what it
#   read) and `evaluate_form` are one level, `evaluate_c(closure,
#   record)`; `record` says whether it records as a resume point, which
#   `evaluated`, the level replay takes up, does not.
# - `weak_head` (a resume point) and `opened` (the head kept) are one;
#   `open` (a resume point) and `stepped` are one.
# - `branch_value` only finds the branch: it is a plain lookup
#   (`branch_of`), and its callers call `branch_under`.
#
# A merged level's `?` would leave the whole level, past the resume
# point's record; it is written `tri!('level, ..)`, which ends the block
# of the level instead.

TEST = ""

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
        work.nested(|work| pausable::run(work, self.evaluate_c(closure, true)))
    }

    /// The value of `closure`: a resume point where `record`
    /// (`waiting.rs`), kept by all it read where it is kept, and the
    /// value of its form.
    fn evaluate_c(self, closure: Closure, record: bool) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            let mark = match point_start::<Value>(resume, record) {
                Ok(mark) => mark,
                Err(gave) => return gave,
            };
            // A value is kept where computing it ended, with the answers it
            // read; read from where it is kept, it reads them again
            // (`waiting.rs`).
            let key = self.kept(closure);
            let store = self.store();
            let read_mark = resume.work().read_mark();
            let result: Result<Value, Wrong> = 'level: {
                if let Some(key) = key
                    && let Some(kept) = store.evaluations.get(&key)
                {
                    break 'level self.read_again(resume.work(), kept.reads).map(|()| kept.value);
                }
                let Closure {
                    source,
                    instance,
                    term,
                    environment,
                } = closure;
                tri!('level, resume.work().step());
                let block = self.world.source(source);
                let value = match block.form(term) {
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
                            Some(site) => tri!(
                                'level,
                                self.sort_level(resume.work(), source, instance, site)
                            ),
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
                        let function = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: function, ..closure }, true))
                        );
                        let mut values = Vec::with_capacity(arguments.len());
                        for argument in arguments.iter() {
                            let value = tri!(
                                'level,
                                call!(resume, self.evaluate_c(Closure { term: argument, ..closure }, true))
                            );
                            values.push(value);
                        }
                        tri!('level, call!(resume, self.apply_c(function, Slice::of(&values))))
                    }
                    Form::TupleType { .. } => store.value(Node::TupleType(closure)),
                    Form::Tuple { fields } => {
                        let mut values = Vec::with_capacity(fields.len());
                        for field in fields.iter() {
                            let value = tri!(
                                'level,
                                call!(resume, self.evaluate_c(Closure { term: field, ..closure }, true))
                            );
                            values.push(value);
                        }
                        store.value(Node::Tuple(store.values(&values)))
                    }
                    Form::Projection { value, field } => {
                        let value = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: value, ..closure }, true))
                        );
                        tri!('level, call!(resume, self.project_c(value, field)))
                    }
                    Form::Match { scrutinee, .. } => {
                        let scrutinee = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: scrutinee, ..closure }, true))
                        );
                        tri!('level, call!(resume, self.match_value_c(scrutinee, closure)))
                    }
                    Form::Sequence { statements, .. } => tri!(
                        'level,
                        call!(
                            resume,
                            self.sequence_from_c(closure, (statements.start().word(), 0), None)
                        )
                    ),
                    Form::Number { .. } | Form::Offset { .. } | Form::List { .. } => {
                        tri!('level, self.literal(resume.work(), closure))
                    }
                    // A proof nothing opens, of its goal, which is closed
                    // (`features/decided.rs`).
                    Form::Decided { goal, .. } => {
                        let goal = Closure {
                            term: goal,
                            environment: Environment::EMPTY,
                            ..closure
                        };
                        let proposition = tri!('level, call!(resume, self.evaluate_c(goal, true)));
                        store.value(Node::Proof { proposition })
                    }
                    Form::Cast {
                        from, to, value, ..
                    } => {
                        let from = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: from, ..closure }, true))
                        );
                        let to = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: to, ..closure }, true))
                        );
                        let value = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: value, ..closure }, true))
                        );
                        self.cast(from, to, value)
                    }
                    Form::Ap {
                        family,
                        left,
                        right,
                        ..
                    } => {
                        let family = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: family, ..closure }, true))
                        );
                        let left = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: left, ..closure }, true))
                        );
                        let right = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: right, ..closure }, true))
                        );
                        store.value(Node::Ap {
                            family,
                            left,
                            right,
                        })
                    }
                    Form::Field { at, type_, field } => {
                        let at = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: at, ..closure }, true))
                        );
                        let type_ = tri!(
                            'level,
                            call!(resume, self.evaluate_c(Closure { term: type_, ..closure }, true))
                        );
                        tri!('level, call!(resume, self.field_address_c(at, type_, field)))
                    }
                    Form::Array { .. } => tri!('level, self.array_value(resume.work(), closure)),
                    // A list of cells seen as an array is the list.
                    Form::Sized { cells, .. } => tri!(
                        'level,
                        call!(resume, self.evaluate_c(Closure { term: cells, ..closure }, true))
                    ),
                    // A move gives new tokens, which nothing opens.
                    Form::Cut { .. } | Form::Mend { .. } => store.value(Node::Waits {
                        head: Head::Moved(closure),
                        spine: Spine::NONE,
                    }),
                    Form::Unknown { .. } => break 'level Err(Wrong::Unread(block.tag(term))),
                };
                match key {
                    Some(key) => {
                        let kept = Kept {
                            value,
                            reads: resume.work().reads_since(store, read_mark),
                        };
                        store.evaluations.fill(key, kept);
                        self.read_again(resume.work(), kept.reads).map(|()| value)
                    }
                    None => Ok(value),
                }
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
        }
    }
'''

FORMS["evaluated"] = '''
    /// The value of `closure`: the level of a closure evaluated, a resume
    /// point (`waiting.rs`), as replay takes it up.
    pub(crate) fn evaluated(self, work: &mut Work<'_>, closure: Closure) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.evaluate_c(closure, false)))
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
        work.nested(|work| pausable::run(work, self.weak_head_c(value, true)))
    }

    /// The weak head of `value`: a resume point where `record`
    /// (`waiting.rs`), kept for the value and for each it opened to.
    fn weak_head_c(self, value: Value, record: bool) -> impl Pausable<Value> {
        #[coroutine]
        move |mut resume: Resume| {
            if !matches!(self.store().node(value), Node::Waits { .. }) {
                return Ok(value);
            }
            let mark = match point_start::<Value>(resume, record) {
                Ok(mark) => mark,
                Err(gave) => return gave,
            };
            let store = self.store();
            // The head is kept, for the value and for each it opened to, each
            // with the answers its own opening read (`waiting.rs`).
            let read_mark = resume.work().read_mark();
            let key = self.under(value);
            let result: Result<Value, Wrong> = 'level: {
                let kept = match store.heads.get(&key) {
                    Some(kept) => kept,
                    None => {
                        let mut opened = vec![(value, read_mark)];
                        let mut at = value;
                        while let Some(next) = tri!('level, call!(resume, self.open_c(at, true))) {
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
                        kept
                    }
                };
                self.read_again(resume.work(), kept.reads).map(|()| kept.value)
            };
            point_end(resume, mark, || Call::Opened(self.under(value)), result)
        }
    }
'''

FORMS["opened"] = '''
    /// The weak head of `value`, which waits: the level of a head opened,
    /// as replay takes it up.
    pub(crate) fn opened(self, work: &mut Work<'_>, value: Value) -> Result<Value, Wrong> {
        work.nested(|work| pausable::run(work, self.weak_head_c(value, false)))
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
        work.nested(|work| pausable::run(work, self.open_c(value, true)))
    }

    /// `value` opened one step: a resume point where `record`
    /// (`waiting.rs`).
    fn open_c(self, value: Value, record: bool) -> impl Pausable<Option<Value>> {
        #[coroutine]
        move |mut resume: Resume| {
            let store = self.store();
            let Node::Waits { head, spine } = store.node(value) else {
                return Ok(None);
            };
            let mark = match point_start::<Option<Value>>(resume, record) {
                Ok(mark) => mark,
                Err(gave) => return gave,
            };
            let result: Result<Option<Value>, Wrong> = 'level: {
                let opened = match head {
                    Head::Variable(level) => match self.store().refined(self.refinements, level) {
                        Some(solution) => {
                            tri!('level, resume.work().step());
                            break 'level call!(resume, self.eliminated_c(solution, spine)).map(Some);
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
                        tri!('level, call!(resume, self.join_opened_c(statement, spine)))
                    }
                    Head::Repeated(_) | Head::Moved(_) => None,
                };
                let opened = match opened {
                    Some(opened) => Some(opened),
                    None => tri!('level, call!(resume, self.match_by_type_c(head, spine))),
                };
                if opened.is_some() {
                    tri!('level, resume.work().step());
                }
                Ok(opened)
            };
            point_end(resume, mark, || Call::Stepped(self.under(value)), result)
        }
    }
'''

FORMS["stepped"] = '''
    /// `value`, which waits, opened one step: the level of a head opened
    /// one step, as replay takes it up.
    pub(crate) fn stepped(self, work: &mut Work<'_>, value: Value) -> Result<Option<Value>, Wrong> {
        work.nested(|work| pausable::run(work, self.open_c(value, false)))
    }
'''

FORMS["branch_value"] = '''
    /// The branch a `match` takes for the constructor `number`, its own
    /// or the default.
    fn branch_of(self, closure: Closure, number: u32) -> Result<luminus_terms::Branch, Wrong> {
        let block = self.world.source(closure.source);
        let Form::Match {
            branches, default, ..
        } = block.form(closure.term)
        else {
            return Err(Wrong::Malformed);
        };
        branches.get(number).or(default).ok_or(Wrong::Malformed)
    }
'''

# The callers of the levels merged call the merged ones.
def merged_calls(text):
    import re
    text = re.sub(
        r"self\.evaluate_c\(\s*([^()]*?),\s*([^()]*?),\s*([^()]*?),\s*([^()]*?)\s*\)",
        lambda m: "self.evaluate_c(Closure { source: %s, instance: %s, environment: %s, term: %s }, true)"
        % (m.group(1), m.group(2), m.group(3), m.group(4)),
        text,
    )
    text = re.sub(r"self\.weak_head_c\(([^()]*?)\)", r"self.weak_head_c(\1, true)", text)
    text = re.sub(r"self\.open_c\(([^()]*?)\)", r"self.open_c(\1, true)", text)
    text = re.sub(
        r"call!\(\s*resume,\s*self\.branch_value_c\(\s*([^,]+?),\s*([^,]+?),\s*(Slice::of\([^)]*\))\s*\)\s*\)",
        r"{ let branch = self.branch_of(\1, \2)?; call!(resume, self.branch_under_c(\1, branch, \3)) }",
        text,
        flags=re.S,
    )
    return text

for name in list(NEW):
    if name not in FORMS:
        NEW[name] = merged_calls(NEW[name])
