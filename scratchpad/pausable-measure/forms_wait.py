# Waiting in place (apply after `forms_outlined.py`): where a kept value
# reads again the answers it read, and the rule holds no reply to one,
# a run that may wait (`head_waited`) does not stop: the read is undone,
# and a frame reads them again, asking for each it holds no reply to and
# waiting for it, its callers' frames kept as they are.

def replace(name, old, new):
    assert old in NEW[name], (name, old[:60])
    NEW[name] = NEW[name].replace(old, new)

WAITING_READ = '''
                    let mut index = 0;
                    loop {
                        let reads = self.store().reads_of(kept.reads);
                        if index == reads.len() {
                            break;
                        }
                        let wanted = reads[index];
                        if resume.work().read_now(wanted) {
                            index += 1;
                            continue;
                        }
                        pausable::ask(resume, wanted);
                        resume = yield pausable::Signal::Pushed;
                    }'''

replace("evaluate", '''            let result = self.read_again(resume.work(), kept.reads).map(|()| kept.value);
            return Start::Done(point_end(
                resume,
                mark,
                || Call::Evaluated {
                    closure,
                    read: self.under(()),
                },
                result,
            ));''', '''            let reads_mark = resume.work().read_mark();
            let result = self.read_again(resume.work(), kept.reads).map(|()| kept.value);
            if matches!(result, Err(Wrong::Stopped)) && pausable::may_wait(resume) {
                resume.work().unstop(reads_mark);
                return pausable::begin_made(resume, move || {
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {''' + WAITING_READ + '''
                        point_end(
                            resume,
                            mark,
                            || Call::Evaluated {
                                closure,
                                read: self.under(()),
                            },
                            Ok(kept.value),
                        )
                    }
                });
            }
            return Start::Done(point_end(
                resume,
                mark,
                || Call::Evaluated {
                    closure,
                    read: self.under(()),
                },
                result,
            ));''')

replace("weak_head", '''            let result = self.read_again(resume.work(), kept.reads).map(|()| kept.value);
            return Start::Done(point_end(resume, mark, || Call::Opened(self.under(value)), result));''', '''            let reads_mark = resume.work().read_mark();
            let result = self.read_again(resume.work(), kept.reads).map(|()| kept.value);
            if matches!(result, Err(Wrong::Stopped)) && pausable::may_wait(resume) {
                resume.work().unstop(reads_mark);
                return pausable::begin_made(resume, move || {
                    #[coroutine]
                    move |mut resume: Resume| -> Result<Value, Wrong> {''' + WAITING_READ + '''
                        point_end(resume, mark, || Call::Opened(self.under(value)), Ok(kept.value))
                    }
                });
            }
            return Start::Done(point_end(resume, mark, || Call::Opened(self.under(value)), result));''')



FORMS = {}
