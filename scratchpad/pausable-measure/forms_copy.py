# Copy frames (`convert_evaluate.py --forms forms_start.py
# forms_merged_start.py forms_copy.py`): no frame holds a `Vec`, an
# iterator or a raw slice across an `.await`. What was a `Vec` or a slice
# is a list on the frame stack's value stack, held as `Values` (an offset
# and a length), pushed where it is made and freed once the call that
# reads it ended; a loop over an iterator is a loop over an index. Every
# coroutine goes through `begin_copy`, whose bound `Copy` is the
# compiler's proof.

import re

def replace(name, old, new):
    assert old in NEW[name], (name, old[:60])
    NEW[name] = NEW[name].replace(old, new)

# Application and tuple: their values on the value stack, set by index.
replace("evaluate", '''                                let mut values = Vec::with_capacity(arguments.len());
                                for argument in arguments.iter() {
                                    let value = tri!(
                                        'arm,
                                        wait!(resume, self.evaluate_start(resume, Closure { term: argument, ..closure }, true))
                                    );
                                    values.push(value);
                                }
                                wait!(resume, self.apply_start(resume, function, Slice::of(&values)))''', '''                                let values = pausable::alloc::<Value>(resume, arguments.len());
                                let mut index = 0;
                                while index < arguments.len() {
                                    let argument = arguments.get(index);
                                    let value = tri!(
                                        'arm,
                                        wait!(resume, self.evaluate_start(resume, Closure { term: argument, ..closure }, true))
                                    );
                                    pausable::set(resume, values, index, value);
                                    index += 1;
                                }
                                let value = wait!(resume, self.apply_start(resume, function, values));
                                pausable::free(resume, values);
                                value''')
replace("evaluate", '''                                let mut values = Vec::with_capacity(fields.len());
                                for field in fields.iter() {
                                    let value = tri!(
                                        'arm,
                                        wait!(resume, self.evaluate_start(resume, Closure { term: field, ..closure }, true))
                                    );
                                    values.push(value);
                                }
                                Ok(store.value(Node::Tuple(store.values(&values))))''', '''                                let values = pausable::alloc::<Value>(resume, fields.len());
                                let mut index = 0;
                                while index < fields.len() {
                                    let field = fields.get(index);
                                    let value = tri!(
                                        'arm,
                                        wait!(resume, self.evaluate_start(resume, Closure { term: field, ..closure }, true))
                                    );
                                    pausable::set(resume, values, index, value);
                                    index += 1;
                                }
                                let tuple = store.value(Node::Tuple(store.values(pausable::read(resume, values))));
                                pausable::free(resume, values);
                                Ok(tuple)''')

# The plain functions that are handed a slice push it.
for name, parameter in (("apply", "arguments"), ("binder_type", "before"), ("result", "binders"),
                        ("fields_and_proofs", "arguments"), ("eliminate", "eliminations")):
    NEW[name] = NEW[name].replace(f"Slice::of({parameter})", f"pausable::push(resume, {parameter})")

replace("apply", "let values = arguments.read();", "let values = pausable::read(resume, arguments);")
replace("apply", "if self.binders(closure) != arguments.read().len() {", "if self.binders(closure) != arguments.len() {")
replace("binder_type", "let before = before.read();", "let before = pausable::read(resume, before);")
replace("result", "let binders = binders.read();", "let binders = pausable::read(resume, binders);")

replace("fields_and_proofs", "let arguments = arguments.read();", "let arguments = pausable::read(resume, arguments);")
replace("fields_and_proofs", '''        let mut remaining = hypotheses.iter();
        let Some(first) = remaining.next() else {
            return Start::Done(Ok(environment));
        };''', '''        if hypotheses.is_empty() {
            return Start::Done(Ok(environment));
        }''')
replace("fields_and_proofs", '''                let mut remaining = remaining;
                let mut next = Some(first);
                while let Some(hypothesis) = next {''', '''                let mut index = 0;
                while index < hypotheses.len() {
                    let hypothesis = hypotheses.get(index);''')
replace("fields_and_proofs", "                    next = remaining.next();", "                    index += 1;")

# A match on a constructor applied: its arguments on the value stack.
replace("match_value", '''                if let Some((global, _, arguments)) = self.rigid_parts(scrutinee) {''', '''                let rigid = self
                    .rigid_parts(scrutinee)
                    .map(|(global, _, arguments)| (global, pausable::push_vec(resume, arguments)));
                if let Some((global, arguments)) = rigid {''')
replace("match_value", '''                    return wait!(
                        resume,
                        self.branch_value_start(resume, closure, number, Slice::of(&arguments))
                    );''', '''                    let value = wait!(
                        resume,
                        self.branch_value_start(resume, closure, number, arguments)
                    );
                    pausable::free(resume, arguments);
                    return value;''')
replace("match_value", '''                if let Node::Proof { .. } = store.node(scrutinee)
                    && let Ok(Some(arguments)) = caught(
                        resume
                            .work()
                            .nested(|work| self.taken_by_its_type(work, scrutinee)),
                    )?
                {
                    return wait!(
                        resume,
                        self.branch_value_start(resume, closure, 0, Slice::of(&arguments))
                    );
                }''', '''                let by_type = match store.node(scrutinee) {
                    Node::Proof { .. } => match caught(
                        resume
                            .work()
                            .nested(|work| self.taken_by_its_type(work, scrutinee)),
                    )? {
                        Ok(Some(arguments)) => Some(pausable::push_vec(resume, arguments)),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some(arguments) = by_type {
                    let value = wait!(
                        resume,
                        self.branch_value_start(resume, closure, 0, arguments)
                    );
                    pausable::free(resume, arguments);
                    return value;
                }''')

# A sequence: the parts taken apart on the value stack.
replace("sequence_from", '''                                    match caught(
                                        resume
                                            .work()
                                            .nested(|work| self.taken_by_its_type(work, scrutinee)),
                                    )? {
                                        Ok(Some(arguments)) => Some((0, arguments)),''', '''                                    match caught(
                                        resume
                                            .work()
                                            .nested(|work| self.taken_by_its_type(work, scrutinee)),
                                    )? {
                                        Ok(Some(arguments)) => Some((0, pausable::push_vec(resume, arguments))),''')
replace("sequence_from", '''                                        Some((number, arguments))
                                    }
                                    None => None,''', '''                                        Some((number, pausable::push_vec(resume, arguments)))
                                    }
                                    None => None,''')
replace("sequence_from", '''                                        return wait!(
                                            resume,
                                            self.branch_under_start(
                                                resume,
                                                here,
                                                branch,
                                                Slice::of(&arguments)
                                            )
                                        );''', '''                                        let value = wait!(
                                            resume,
                                            self.branch_under_start(resume, here, branch, arguments)
                                        );
                                        pausable::free(resume, arguments);
                                        return value;''')
replace("sequence_from", '''                                    environment = wait!(
                                        resume,
                                        self.fields_and_proofs_start(
                                            resume,
                                            here,
                                            Slice::of(&arguments),
                                            fields,
                                            hypotheses
                                        )
                                    )?;''', '''                                    environment = wait!(
                                        resume,
                                        self.fields_and_proofs_start(
                                            resume,
                                            here,
                                            arguments,
                                            fields,
                                            hypotheses
                                        )
                                    )?;
                                    pausable::free(resume, arguments);''')

# An open: the fields by an index.
replace("sequence_from", '''                            for field in 0..names.len() as u32 {
                                let projected =
                                    wait!(resume, self.project_start(resume, value, field))?;
                                environment = store.push(environment, projected);
                            }''', '''                            let mut field = 0;
                            while field < names.len() as u32 {
                                let projected =
                                    wait!(resume, self.project_start(resume, value, field))?;
                                environment = store.push(environment, projected);
                                field += 1;
                            }''')

# A join point: the rest of its spine made before the coroutine, its
# arguments pushed for the call.
replace("join_opened", '''        if let Ends::Unbounded = ends {
            return Start::Done(Ok(None));
        }''', '''        if let Ends::Unbounded = ends {
            return Start::Done(Ok(None));
        }
        let mut rest = Spine::NONE;
        for elimination in &eliminations[1..] {
            rest = store.extend(rest, *elimination);
        }''')
replace("join_opened", '''                let mut rest = Spine::NONE;
                for elimination in &eliminations[1..] {
                    rest = store.extend(rest, *elimination);
                }
                wait!''', '''                wait!''')
replace("join_opened", '''                        wait!(
                            resume,
                            self.apply_start(resume, function, Slice::of(store.list(arguments)))
                        )?''', '''                        let given = pausable::push(resume, store.list(arguments));
                        let applied = wait!(resume, self.apply_start(resume, function, given))?;
                        pausable::free(resume, given);
                        applied''')

# The chain a head opened through, grown on the value stack.
replace("weak_head", '''                    let mut opened = vec![(value, read_mark)];
                    let mut at = value;
                    while let Some(next) = tri!('level, wait!(resume, self.open_start(resume, at, true))) {
                        at = next;
                        opened.push((at, resume.work().read_mark()));
                    }
                    for &(each, from) in &opened[1..] {''', '''                    let mut opened = pausable::push(resume, &[(value, read_mark)]);
                    let mut at = value;
                    while let Some(next) = tri!('level, wait!(resume, self.open_start(resume, at, true))) {
                        at = next;
                        opened = pausable::grow(resume, opened, (at, resume.work().read_mark()));
                    }
                    for &(each, from) in &pausable::read(resume, opened)[1..] {''')
replace("weak_head", '''                    store.heads.fill(key, kept);
                    self.read_again''', '''                    store.heads.fill(key, kept);
                    pausable::free(resume, opened);
                    self.read_again''')

# A match by type: the arguments and the eliminations pushed before the
# coroutine.
replace("match_by_type", '''        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                let taken = wait!(
                    resume,
                    self.branch_value_start(resume, closure, 0, Slice::of(&arguments))
                )?;
                wait!(
                    resume,
                    self.eliminate_start(resume, taken, Slice::of(&eliminations[at + 1..]))
                )
                .map(Some)
            },
        )''', '''        let eliminations = pausable::push_vec(resume, eliminations);
        let arguments = pausable::push_vec(resume, arguments);
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Option<Value>, Wrong> {
                let taken = wait!(
                    resume,
                    self.branch_value_start(resume, closure, 0, arguments)
                )?;
                let value = wait!(
                    resume,
                    self.eliminate_start(resume, taken, eliminations.from(at + 1))
                )
                .map(Some);
                pausable::free(resume, eliminations);
                value
            },
        )''')

replace("eliminated", '''        // The callee reads the eliminations from this frame, which keeps
        // them.
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                wait!(resume, self.eliminate_start(resume, value, Slice::of(&eliminations)))
            },
        )''', '''        let eliminations = pausable::push_vec(resume, eliminations);
        pausable::begin(
            resume,
            #[coroutine]
            move |mut resume: Resume| -> Result<Value, Wrong> {
                let value = wait!(resume, self.eliminate_start(resume, value, eliminations));
                pausable::free(resume, eliminations);
                value
            },
        )''')

replace("eliminate", "        if eliminations.read().is_empty() {", "        if eliminations.len() == 0 {")
replace("eliminate", '''                let eliminations = eliminations.read();
                let mut value = value;
                for &elimination in eliminations {
                    value = match elimination {
                        Elimination::Apply(arguments) => {
                            let arguments = self.store().list(arguments).to_vec();
                            wait!(resume, self.apply_start(resume, value, Slice::of(&arguments)))?
                        }''', '''                let mut value = value;
                let mut index = 0;
                while index < eliminations.len() {
                    let elimination = pausable::read(resume, eliminations)[index];
                    index += 1;
                    value = match elimination {
                        Elimination::Apply(arguments) => {
                            let arguments = pausable::push(resume, self.store().list(arguments));
                            let applied = wait!(resume, self.apply_start(resume, value, arguments))?;
                            pausable::free(resume, arguments);
                            applied
                        }''')

for name in NEW:
    NEW[name] = NEW[name].replace("Slice<", "Values<").replace("pausable::begin(", "pausable::begin_copy(")
    assert "Slice::of" not in NEW[name], name
    assert "Vec<" not in NEW[name] or name in (), name

FORMS = {}
