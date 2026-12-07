//! One error or one warning: its code, its place, what its message names,
//! its notes and the edits that fix it.
//!
//! A diagnostic holds no written message. It holds a template and the
//! values the template names, so whatever a message says is a value a
//! program reads without reading the message, and making a diagnostic
//! formats nothing. The place is whatever its holder can keep: the
//! checker keeps a place that does not move when the text before a
//! statement changes, and `map_places` turns it into a `Location`, the
//! bytes of a file, when the diagnostic is written.
//!
//! Time: making a diagnostic is O(the values it names); writing its
//! message is O(what is written). Space: the values it names, its notes
//! and its edits.

use std::fmt::Write;

use luminus_structures::Id;

use crate::Code;

/// One file of a run.
pub struct SourceFile;

/// The number of a file among the files of a run.
pub type File = Id<SourceFile>;

/// The bytes of a file from `start` to before `end`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Location {
    pub file: File,
    pub start: u32,
    pub end: u32,
}

/// Something a message names.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Value {
    /// A name, a token or a term, written as the source would write it. A
    /// numeral of the program is a text too, since it may pass any width.
    Text(String),
    /// A count of things, as the number of arguments of a call.
    Count(u64),
    /// Values in order, as the tokens that could stand at a place.
    List(Vec<Value>),
    /// Values by name in order, as the variables of a counterexample.
    Record(Vec<(String, Value)>),
}

impl Value {
    /// The value as a message writes it. O(what is written).
    #[must_use]
    pub fn written(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }

    /// Writes the value as a message does: a list and a record on one
    /// line, their parts separated by `, `. O(what is written).
    fn write(&self, out: &mut String) {
        match self {
            Self::Text(text) => out.push_str(text),
            Self::Count(count) => write!(out, "{count}").expect("a string takes any text"),
            Self::List(values) => {
                for (index, value) in values.iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    value.write(out);
                }
            }
            Self::Record(fields) => {
                for (index, (name, value)) in fields.iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(name);
                    out.push_str(" = ");
                    value.write(out);
                }
            }
        }
    }
}

/// What a diagnostic or a note says: a template and the values it names.
///
/// A hole of the template is `{name}`, a name of small letters and `_`
/// between braces with nothing else, and stands for the value of that
/// name. Any other brace is itself, so a template writes `{ e }` freely.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Message {
    template: &'static str,
    data: Vec<(&'static str, Value)>,
}

impl Message {
    /// A message that names nothing. An empty template says no more than
    /// the title of the code.
    #[must_use]
    pub fn new(template: &'static str) -> Self {
        Self {
            template,
            data: Vec::new(),
        }
    }

    /// The message with one more value, after those it has.
    #[must_use]
    pub fn with(mut self, name: &'static str, value: Value) -> Self {
        self.data.push((name, value));
        self
    }

    /// The message with the value it names `name` given by `with`, from
    /// the one it had or none, in its place, or after those it has.
    #[must_use]
    pub fn replaced(
        mut self,
        name: &'static str,
        with: impl FnOnce(Option<Value>) -> Value,
    ) -> Self {
        match self.data.iter().position(|(key, _)| *key == name) {
            Some(at) => {
                let old = std::mem::replace(&mut self.data[at].1, Value::Count(0));
                self.data[at].1 = with(Some(old));
            }
            None => self.data.push((name, with(None))),
        }
        self
    }

    /// The same values under another template, where what is known of
    /// them says more.
    #[must_use]
    pub fn reworded(mut self, template: &'static str) -> Self {
        self.template = template;
        self
    }

    /// The values the message names, in the order they were given.
    #[must_use]
    pub fn data(&self) -> &[(&'static str, Value)] {
        &self.data
    }

    /// The value the message names `name`, where it names one.
    #[must_use]
    pub fn value(&self, name: &str) -> Option<&Value> {
        self.data
            .iter()
            .find(|(key, _)| *key == name)
            .map(|(_, value)| value)
    }

    /// Whether the message says nothing.
    #[must_use]
    pub(crate) fn is_empty(&self) -> bool {
        self.template.is_empty()
    }

    /// Writes the template with each hole filled. O(what is written) times
    /// the number of values, which is a few.
    ///
    /// # Panics
    ///
    /// In a build with debug assertions, when a hole names no value.
    pub fn write(&self, out: &mut String) {
        let mut rest = self.template;
        while let Some(open) = rest.find('{') {
            out.push_str(&rest[..open]);
            let after = &rest[open + 1..];
            let length = after
                .bytes()
                .take_while(|byte| byte.is_ascii_lowercase() || *byte == b'_')
                .count();
            if length > 0 && after.as_bytes().get(length) == Some(&b'}') {
                let name = &after[..length];
                let value = self.data.iter().find(|(key, _)| *key == name);
                debug_assert!(value.is_some(), "no value for {{{name}}}");
                if let Some((_, value)) = value {
                    value.write(out);
                }
                rest = &after[length + 1..];
            } else {
                out.push('{');
                rest = after;
            }
        }
        out.push_str(rest);
    }
}

/// A further place the reader has to see, and what is there.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Note<Place> {
    pub(crate) place: Place,
    pub(crate) message: Message,
}

/// One edit of a fix: what stands at the place gives way to the
/// replacement. An empty place inserts and an empty replacement deletes.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Edit<Place> {
    pub(crate) place: Place,
    pub(crate) replacement: String,
}

/// One error or one warning. Which of the two is told by its code.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Diagnostic<Place> {
    pub code: Code,
    pub place: Place,
    pub message: Message,
    pub(crate) notes: Vec<Note<Place>>,
    /// The fix: applied together or not at all. Empty where the compiler
    /// knows no edit that is sure to be what was meant.
    pub edits: Vec<Edit<Place>>,
    /// The section of its rule its maker found it by, by its place among
    /// the sections of the code (`found_by`); none where the maker named
    /// none.
    section: Option<u8>,
}

impl<Place> Diagnostic<Place> {
    /// A diagnostic with no note and no edit.
    #[must_use]
    pub fn new(code: Code, place: Place, message: Message) -> Self {
        Self {
            code,
            place,
            message,
            notes: Vec::new(),
            edits: Vec::new(),
            section: None,
        }
    }

    /// The diagnostic found by the rule of `section`, one of the sections
    /// of its code: a diagnostic names the one section whose rule the
    /// program broke at its place (`language/errors.md`). A code of one
    /// section needs none named.
    ///
    /// # Panics
    ///
    /// In a build with debug assertions, where `section` is none of the
    /// sections of the code.
    #[must_use]
    pub fn found_by(mut self, section: &str) -> Self {
        let at = self.code.rules().iter().position(|rule| *rule == section);
        debug_assert!(
            at.is_some(),
            "{section} is no section of the rule of {}",
            self.code
        );
        self.section = at.and_then(|at| u8::try_from(at).ok());
        self
    }

    /// The section of `language/` whose rule the program broke at its
    /// place: the one its maker found it by, or the only one of its code.
    /// A code of several sections whose maker named none gives them all,
    /// which the net of programs refuses (`luminus_cli`,
    /// `tests/programs.rs`).
    #[must_use]
    pub fn rules(&self) -> &'static [&'static str] {
        let all = self.code.rules();
        match self.section {
            Some(at) => &all[usize::from(at)..=usize::from(at)],
            None => all,
        }
    }

    /// The diagnostic with one more note.
    #[must_use]
    pub fn with_note(mut self, place: Place, message: Message) -> Self {
        self.notes.push(Note { place, message });
        self
    }

    /// The diagnostic with one more edit of its fix.
    #[must_use]
    pub fn with_edit(mut self, place: Place, replacement: impl Into<String>) -> Self {
        self.edits.push(Edit {
            place,
            replacement: replacement.into(),
        });
        self
    }

    /// The same diagnostic with every place, of its own, of its notes and
    /// of its edits, turned by `place`. O(notes + edits).
    #[must_use]
    pub fn map_places<Other>(self, mut place: impl FnMut(Place) -> Other) -> Diagnostic<Other> {
        Diagnostic {
            code: self.code,
            place: place(self.place),
            message: self.message,
            notes: self
                .notes
                .into_iter()
                .map(|note| Note {
                    place: place(note.place),
                    message: note.message,
                })
                .collect(),
            edits: self
                .edits
                .into_iter()
                .map(|edit| Edit {
                    place: place(edit.place),
                    replacement: edit.replacement,
                })
                .collect(),
            section: self.section,
        }
    }
}
