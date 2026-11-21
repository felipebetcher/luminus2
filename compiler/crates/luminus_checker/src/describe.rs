//! A value written out, for whoever reads what the checker found while it
//! is measured against the kernel (`scratchpad/kernel-on-machine/`).

use luminus_terms::{Form, Read};

use crate::World;
use crate::evaluate::Reader;
use crate::values::{Elimination, Head, Level, Node, Refinements, Resume, Source, Value};
use crate::waiting::Work;
use crate::world::{Clock, Fault, Wrong};

impl World<'_> {
    /// What a fault says, its types written out.
    pub fn describe(&self, fault: Fault) -> String {
        let at = fault
            .term
            .map(|term| format!("{:?}", self.block.tag(term)))
            .unwrap_or_default();
        let wrong = match fault.wrong {
            Wrong::Mismatch { found, expected } => format!(
                "Mismatch found={} expected={}",
                found.map_or("-".to_owned(), |found| self.written(found, 0, 4)),
                self.written(expected, 0, 4)
            ),
            Wrong::Usage { usage, path, .. } => {
                format!("Usage({usage:?}) path={:?}", self.path_node(path).fields)
            }
            Wrong::Captured { join, .. } => format!("Captured join={join}"),
            wrong => format!("{wrong:?}"),
        };
        format!("{wrong} at {at}")
    }

    /// A source by what it is: `w` for the block in work, and an imported
    /// block by the least way to it through the imports (`import_way`).
    fn written_source(&self, source: Source) -> String {
        match source {
            Source::Work => "w".to_owned(),
            Source::Imported(held) => match self.import_way(held) {
                Some(way) => {
                    let slots: Vec<String> = self
                        .import_ways
                        .get(way)
                        .iter()
                        .map(u32::to_string)
                        .collect();
                    format!("i{}", slots.join("/"))
                }
                None => "i?".to_owned(),
            },
        }
    }

    /// A level by what it is: each atom, its block, the sites of the
    /// mentions of its instance and its site, and its steps.
    fn written_level(&self, level: Level) -> String {
        let atoms: Vec<String> = self
            .store
            .atoms(level)
            .iter()
            .map(|atom| match atom.at {
                None => format!("+{}", atom.steps),
                Some((source, instance, site)) => format!(
                    "{}{}:{site:?}+{}",
                    self.written_source(source),
                    self.instance_sites(instance)
                        .map_or("?".to_owned(), |sites| format!("{sites:?}")),
                    atom.steps
                ),
            })
            .collect();
        format!("[{}]", atoms.join(", "))
    }

    fn written(&self, value: Value, depth: u32, fuel: u32) -> String {
        crate::waiting::for_words(|work| self.written_in(work, value, depth, fuel))
    }

    fn written_in(&self, work: &mut Work<'_>, value: Value, depth: u32, fuel: u32) -> String {
        if fuel == 0 {
            return "…".to_owned();
        }
        work.nested(|work| Ok(self.written_head(work, value, depth, fuel)))
            .unwrap_or_else(|_| "…".to_owned())
    }

    fn written_head(&self, work: &mut Work<'_>, value: Value, depth: u32, fuel: u32) -> String {
        let reader = Reader {
            world: self,
            clock: Clock {
                declared: u32::MAX,
                position: 0,
            },
            refinements: Refinements::NONE,
            context: crate::world::Context::EMPTY,
            depth: 0,
        };
        let source = |source: Source| self.written_source(source);
        match self.store.node(value) {
            Node::Sort { class, level } => {
                format!("Type{class:?}@{}", self.written_level(level))
            }
            Node::FunctionType { kind, closure } => {
                let count = reader.binders(closure);
                let mut binders = Vec::new();
                let mut variables = Vec::new();
                for index in 0..count {
                    let Ok(type_) = reader.binder_type(work, closure, &variables) else {
                        return "fn(?)".to_owned();
                    };
                    let mark = reader
                        .binder_mark(closure, index)
                        .map_or(String::new(), |mark| format!("{mark:?} "));
                    let written = self.written_in(work, type_, depth + index as u32, fuel - 1);
                    binders.push(format!("{mark}{written}"));
                    variables.push(self.store.variable(depth + index as u32));
                }
                let result = reader
                    .result(work, closure, &variables)
                    .map_or("?".to_owned(), |result| {
                        self.written_in(work, result, depth + count as u32, fuel - 1)
                    });
                format!("fn{kind:?}({}) -> {result}", binders.join(", "))
            }
            Node::Function { closure, .. } => {
                format!("λ{:?}", self.source(closure.source).tag(closure.term))
            }
            Node::TupleType(closure) => {
                let count = reader.binders(closure);
                format!("tuple-type/{count}")
            }
            Node::Tuple(values) => format!(
                "({})",
                self.store
                    .list(values)
                    .iter()
                    .map(|value| self.written_in(work, *value, depth, fuel - 1))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Node::Rigid {
                global, arguments, ..
            } => format!(
                "{}.{}({})",
                source(global.source),
                global.member.index(),
                self.store
                    .list(arguments)
                    .iter()
                    .map(|value| self.written_in(work, *value, depth, fuel - 1))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Node::Natural { magnitude, .. } => {
                luminus_structures::natural::to_decimal(self.store.words(magnitude))
            }
            Node::Offset { by, rest, .. } => format!(
                "{}+{}",
                luminus_structures::natural::to_decimal(self.store.words(by)),
                self.written_in(work, rest, depth, fuel - 1)
            ),
            Node::Allocated { part, .. } => format!("allocated.{part}"),
            Node::Word {
                negative,
                magnitude,
                ..
            } => format!(
                "{}{}w",
                if negative { "-" } else { "" },
                luminus_structures::natural::to_decimal(self.store.words(magnitude))
            ),
            Node::Ap {
                family,
                left,
                right,
            } => format!(
                "ap({}, {}, {})",
                self.written_in(work, family, depth, fuel - 1),
                self.written_in(work, left, depth, fuel - 1),
                self.written_in(work, right, depth, fuel - 1)
            ),
            Node::Family(_) => "family".to_owned(),
            Node::Proof { proposition } => {
                format!(
                    "proof({})",
                    self.written_in(work, proposition, depth, fuel - 1)
                )
            }
            Node::Waits { head, spine } => {
                let mut written = match head {
                    Head::Variable(level) => format!("v{level}"),
                    Head::Global(global, _) => {
                        let form = self
                            .source(global.source)
                            .declaration(global.member)
                            .map(|declaration| {
                                match self.source(global.source).form(declaration.type_()) {
                                    Form::FunctionType { .. } => "fn",
                                    _ => "",
                                }
                            })
                            .unwrap_or("");
                        format!("{}.{}{form}", source(global.source), global.member.index())
                    }
                    Head::Join(_) => "join".to_owned(),
                    Head::Repeated(_) => "repeated".to_owned(),
                    Head::Moved(_) => "moved".to_owned(),
                    Head::Unanswered(id) => match self.store.waiting_of(id).resume {
                        Resume::Value(stands) => {
                            format!("waits({})", self.written_in(work, stands, depth, fuel - 1))
                        }
                        Resume::Closure(_) => "waits".to_owned(),
                    },
                    Head::Cast(cast) => format!(
                        "cast({}, {}, {})",
                        self.written_in(work, cast.from, depth, fuel - 1),
                        self.written_in(work, cast.to, depth, fuel - 1),
                        self.written_in(work, cast.value, depth, fuel - 1)
                    ),
                };
                for elimination in self.store.eliminations(spine) {
                    written = match elimination {
                        Elimination::Apply(arguments) => format!(
                            "{written}({})",
                            self.store
                                .list(arguments)
                                .iter()
                                .map(|value| self.written_in(work, *value, depth, fuel - 1))
                                .collect::<Vec<_>>()
                                .join(", ")
                        ),
                        Elimination::Project(field) => format!("{written}.{field}"),
                        Elimination::Field { field, .. } => format!("{written}.&{field}"),
                        Elimination::Match(_) => format!("match {written}"),
                        Elimination::Take(_) => format!("take {written}"),
                    };
                }
                written
            }
        }
    }
}
