//! Reading the reference: each program of `programs/` and what the model
//! says of it, `model/` (`README.md` here says both languages). The
//! search reads the same files (`scratchpad/proof/search/holes.ml`).
//!
//! Time: O(the length of a file) to read it.

use std::fmt;
use std::path::{Path, PathBuf};

// ------------------------------------------------------------ S-expressions

/// An S-expression: a word or a list.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Expression {
    Word(String),
    List(Vec<Expression>),
}

/// Every S-expression of a text, `;` to the end of a line a comment.
pub fn expressions(text: &str) -> Result<Vec<Expression>, String> {
    let mut words = Words {
        text: text.as_bytes(),
        at: 0,
    };
    let all = words.many()?;
    if words.at < words.text.len() {
        return Err(format!("a `)` with no `(` at {}", words.at));
    }
    Ok(all)
}

struct Words<'t> {
    text: &'t [u8],
    at: usize,
}

impl Words<'_> {
    fn skip(&mut self) {
        while let Some(&c) = self.text.get(self.at) {
            match c {
                b' ' | b'\t' | b'\n' | b'\r' => self.at += 1,
                b';' => {
                    while self.text.get(self.at).is_some_and(|&c| c != b'\n') {
                        self.at += 1;
                    }
                }
                _ => return,
            }
        }
    }

    /// The expressions up to a `)` or the end, a loop and not a nesting
    /// for the items of a list; a list nested is one call deeper.
    fn many(&mut self) -> Result<Vec<Expression>, String> {
        let mut items = Vec::new();
        loop {
            self.skip();
            match self.text.get(self.at) {
                None | Some(b')') => return Ok(items),
                Some(b'(') => {
                    self.at += 1;
                    let inner = self.many()?;
                    if self.text.get(self.at) != Some(&b')') {
                        return Err("a list not closed".to_string());
                    }
                    self.at += 1;
                    items.push(Expression::List(inner));
                }
                Some(_) => {
                    let start = self.at;
                    while self
                        .text
                        .get(self.at)
                        .is_some_and(|c| !b" \t\n\r();".contains(c))
                    {
                        self.at += 1;
                    }
                    let word = std::str::from_utf8(&self.text[start..self.at])
                        .map_err(|e| e.to_string())?;
                    items.push(Expression::Word(word.to_string()));
                }
            }
        }
    }
}

impl Expression {
    pub fn word(&self) -> Result<&str, String> {
        match self {
            Expression::Word(word) => Ok(word),
            Expression::List(_) => Err(format!("a word where `{self}` is")),
        }
    }

    pub fn list(&self) -> Result<&[Expression], String> {
        match self {
            Expression::List(items) => Ok(items),
            Expression::Word(word) => Err(format!("a list where `{word}` is")),
        }
    }

    pub fn number(&self) -> Result<u32, String> {
        self.word()?
            .parse()
            .map_err(|_| format!("a number where `{self}` is"))
    }

    /// The list's head word and the rest.
    pub fn tagged(&self) -> Result<(&str, &[Expression]), String> {
        match self.list()? {
            [head, rest @ ..] => Ok((head.word()?, rest)),
            [] => Err("an empty list".to_string()),
        }
    }
}

impl fmt::Display for Expression {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Expression::Word(word) => f.write_str(word),
            Expression::List(items) => {
                f.write_str("(")?;
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        f.write_str(" ")?;
                    }
                    write!(f, "{item}")?;
                }
                f.write_str(")")
            }
        }
    }
}

// ------------------------------------------------------------ values

/// A value with no name in it: a mark's, and the model's.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Term {
    Atom(u32),
    /// A head over parts, at least one.
    Node(u32, Vec<Term>),
    Next(Box<Term>),
    Through(Vec<Term>),
    Loop(u32),
    Select(Box<Term>),
    Wrap(Box<Term>),
    Checked(u32),
    Asking(u32),
    Whole(u32, Box<Term>),
    Settled(Box<Term>),
    Rounding(u32),
    Hole(HoleName),
}

/// A hole as the model names it: by its block and what its maker said of
/// it, or as a part of a hole's imitation.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum HoleName {
    Described {
        block: u32,
        decided: bool,
        code: u32,
        arguments: Vec<Term>,
    },
    Part {
        whole: Box<HoleName>,
        head: u32,
        index: u32,
    },
}

pub const NAT: u32 = 3;
pub const BOOL: u32 = 4;
pub const LIST: u32 = 7;
pub const PAIR: u32 = 8;

/// `node h` over no parts is the atom `h`, as the language rebuilds it.
fn node(head: u32, parts: Vec<Term>) -> Term {
    if parts.is_empty() {
        Term::Atom(head)
    } else {
        Term::Node(head, parts)
    }
}

impl Term {
    pub fn read(e: &Expression) -> Result<Term, String> {
        Ok(match e {
            Expression::Word(word) => match word.as_str() {
                "Nat" => Term::Atom(NAT),
                "Bool" => Term::Atom(BOOL),
                _ => Term::Atom(e.number()?),
            },
            Expression::List(_) => {
                let (tag, rest) = e.tagged()?;
                let one = |i: usize| -> Result<Box<Term>, String> {
                    Ok(Box::new(Term::read(rest.get(i).ok_or("a part missing")?)?))
                };
                let all = || rest.iter().map(Term::read).collect::<Result<Vec<_>, _>>();
                match (tag, rest.len()) {
                    ("List", 1) => node(LIST, all()?),
                    ("Pair", 2) => node(PAIR, all()?),
                    ("node", n) if n >= 1 => node(
                        rest[0].number()?,
                        rest[1..].iter().map(Term::read).collect::<Result<_, _>>()?,
                    ),
                    ("next", 1) => Term::Next(one(0)?),
                    ("thr", _) => Term::Through(all()?),
                    ("loop", 1) => Term::Loop(rest[0].number()?),
                    ("sel", 1) => Term::Select(one(0)?),
                    ("wrap", 1) => Term::Wrap(one(0)?),
                    ("checked", 1) => Term::Checked(rest[0].number()?),
                    ("asking", 1) => Term::Asking(rest[0].number()?),
                    ("whole", 2) => Term::Whole(rest[0].number()?, one(1)?),
                    ("settled", 1) => Term::Settled(one(0)?),
                    ("rounding", 1) => Term::Rounding(rest[0].number()?),
                    ("hole" | "decided" | "part", _) => Term::Hole(HoleName::read(e)?),
                    _ => return Err(format!("a value where `{e}` is")),
                }
            }
        })
    }
}

impl HoleName {
    pub fn read(e: &Expression) -> Result<HoleName, String> {
        match e.tagged()? {
            (tag @ ("hole" | "decided"), [block, description]) => {
                let (code, arguments) = match description.list()? {
                    [code, arguments @ ..] => (code.number()?, arguments),
                    [] => return Err(format!("a description where `{description}` is")),
                };
                Ok(HoleName::Described {
                    block: block.number()?,
                    decided: tag == "decided",
                    code,
                    arguments: arguments.iter().map(Term::read).collect::<Result<_, _>>()?,
                })
            }
            ("part", [whole, head, index]) => Ok(HoleName::Part {
                whole: Box::new(HoleName::read(whole)?),
                head: head.number()?,
                index: index.number()?,
            }),
            _ => Err(format!("a hole where `{e}` is")),
        }
    }
}

// ------------------------------------------------------------ programs

/// A name a pattern binds, as the program writes it.
pub type Name = String;

/// What a pattern binds: a name, nothing, or the items of a list, the
/// atom 0 for an item the list lacks.
#[derive(Clone, Debug)]
pub enum Pattern {
    Name(Name),
    Nothing,
    Items(Vec<Pattern>),
}

/// A value a run computes: a term, a list, or a part of either.
#[derive(Clone, Debug)]
pub enum Value {
    Atom(u32),
    Name(Name),
    Node(u32, Vec<Value>),
    /// `inner` under `head`, `times` times.
    Nest {
        times: u32,
        head: u32,
        inner: Box<Value>,
    },
    Next(Box<Value>),
    Through(Vec<Value>),
    Loop(u32),
    Select(Box<Value>),
    Wrap(Box<Value>),
    Checked(u32),
    Asking(u32),
    Whole(u32, Box<Value>),
    Settled(Box<Value>),
    Rounding(u32),
    List(Vec<Value>),
    Item(Box<Value>, u32),
    Length(Box<Value>),
    /// The hole a decided hole is.
    Decided(Box<Value>),
}

#[derive(Clone, Debug)]
pub enum Condition {
    Equal(Value, Value),
    IsHole(Value),
}

/// A rule's run, each form a verb of Engine.v's `prog` (`README.md`,
/// Runs). `giving` is read as the `holes` and `checks` it stands for.
#[derive(Clone, Debug)]
pub enum Run {
    Answer(Value),
    Refuse(Value),
    TakenBack,
    Give(Name),
    Tell {
        hole: Value,
        value: Value,
        then: Box<Run>,
    },
    Head {
        hole: Value,
        head: Pattern,
        then: Box<Run>,
    },
    Parts {
        hole: Value,
        parts: Pattern,
        then: Box<Run>,
    },
    Settled {
        hole: Value,
        value: Pattern,
        found: Box<Run>,
        open: Box<Run>,
    },
    KnownBy {
        code: u32,
        body: Box<Run>,
        value: Pattern,
        found: Box<Run>,
        open: Box<Run>,
    },
    Hole {
        code: u32,
        arguments: Value,
        hole: Pattern,
        then: Box<Run>,
    },
    Holes {
        site: u32,
        arguments: Value,
        holes: Vec<Pattern>,
        then: Box<Run>,
    },
    Check {
        codes: Vec<u32>,
        arguments: Value,
        then: Box<Run>,
    },
    MakeDecided {
        arguments: Value,
        decided: Pattern,
        then: Box<Run>,
    },
    Decide {
        decided: Value,
        value: Value,
        then: Box<Run>,
    },
    Bound {
        decided: Value,
        value: Pattern,
        then: Box<Run>,
    },
    AsDecided {
        value: Value,
        decided: Pattern,
        yes: Box<Run>,
        no: Box<Run>,
    },
    Attempt {
        body: Box<Run>,
        answer: Pattern,
        kept: Box<Run>,
        refusal: Pattern,
        failed: Box<Run>,
    },
    Try(Box<Run>),
    Asks {
        question: u32,
        arguments: Value,
        answer: Pattern,
        then: Box<Run>,
    },
    Ruled {
        question: u32,
        arguments: Value,
        answer: Pattern,
        answered: Box<Run>,
        result: Pattern,
        other: Box<Run>,
    },
    TellFact {
        fact: u32,
        value: Value,
        then: Box<Run>,
    },
    AtLeast {
        fact: u32,
        value: Value,
        then: Box<Run>,
    },
    FinalValue {
        fact: u32,
        value: Pattern,
        then: Box<Run>,
    },
    WholeValue {
        fact: u32,
        value: Pattern,
        then: Box<Run>,
    },
    If {
        condition: Condition,
        yes: Box<Run>,
        no: Box<Run>,
    },
    Let {
        pattern: Pattern,
        value: Value,
        then: Box<Run>,
    },
    Case {
        value: Value,
        head: Pattern,
        parts: Pattern,
        yes: Box<Run>,
        no: Box<Run>,
    },
}

/// How block 0 must end, in every order: the program's mark.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Mark {
    Answer(Term),
    Refused,
    Fault,
    Undecided,
}

#[derive(Clone, Debug)]
pub struct Rule {
    pub code: u32,
    pub arguments: Pattern,
    pub run: Run,
}

#[derive(Clone, Debug)]
pub struct Program {
    pub rules: Vec<Rule>,
    pub mark: Mark,
    /// Each a root of block 0's error (`;~ ROOT`).
    pub roots: Vec<Root>,
}

impl Program {
    pub fn read(text: &str) -> Result<Program, String> {
        let all: Vec<&str> = text
            .lines()
            .filter_map(|line| line.trim().strip_prefix(";~ "))
            .collect();
        let roots = all
            .iter()
            .filter_map(|mark| mark.strip_prefix("ROOT "))
            .map(|root| match expressions(root)?.as_slice() {
                [one] => Root::read(one),
                _ => Err(format!("a root where `{root}` is")),
            })
            .collect::<Result<Vec<_>, String>>()?;
        let marks: Vec<&str> = all
            .iter()
            .copied()
            .filter(|mark| !mark.starts_with("ROOT "))
            .collect();
        let mark = match marks.as_slice() {
            [mark] => Mark::read(mark)?,
            _ => return Err("a program has one mark".to_string()),
        };
        let rules = expressions(text)?
            .iter()
            .map(|e| match e.tagged()? {
                ("rule", [code, pattern, run]) => Ok(Rule {
                    code: code.number()?,
                    arguments: Pattern::read(pattern)?,
                    run: Run::read(run)?,
                }),
                _ => Err(format!("a rule where `{e}` is")),
            })
            .collect::<Result<_, String>>()?;
        Ok(Program { rules, mark, roots })
    }

    /// The blocks the program runs: a rule 11 gives a second, a rule 12 a
    /// third.
    pub fn blocks(&self) -> u32 {
        let has = |code| self.rules.iter().any(|rule| rule.code == code);
        if has(12) {
            3
        } else if has(11) {
            2
        } else {
            1
        }
    }
}

impl Mark {
    fn read(text: &str) -> Result<Mark, String> {
        match expressions(text)?.as_slice() {
            [Expression::Word(w), value] if w == "ANSWER" => Ok(Mark::Answer(Term::read(value)?)),
            [Expression::Word(w)] if w == "REFUSED" => Ok(Mark::Refused),
            [Expression::Word(w)] if w == "FAULT" => Ok(Mark::Fault),
            [Expression::Word(w)] if w == "UNDECIDED" => Ok(Mark::Undecided),
            _ => Err(format!(
                "a mark is ANSWER v, REFUSED, FAULT or UNDECIDED, not `{text}`"
            )),
        }
    }
}

impl Pattern {
    fn read(e: &Expression) -> Result<Pattern, String> {
        Ok(match e {
            Expression::Word(w) if w == "_" => Pattern::Nothing,
            Expression::Word(w) => Pattern::Name(w.clone()),
            Expression::List(items) => {
                Pattern::Items(items.iter().map(Pattern::read).collect::<Result<_, _>>()?)
            }
        })
    }
}

impl Value {
    fn read(e: &Expression) -> Result<Value, String> {
        Ok(match e {
            Expression::Word(w) => match w.as_str() {
                "Nat" => Value::Atom(NAT),
                "Bool" => Value::Atom(BOOL),
                _ => match w.parse() {
                    Ok(n) => Value::Atom(n),
                    Err(_) => Value::Name(w.clone()),
                },
            },
            Expression::List(_) => {
                let (tag, rest) = e.tagged()?;
                let one = |i: usize| -> Result<Box<Value>, String> {
                    Ok(Box::new(Value::read(rest.get(i).ok_or("a part missing")?)?))
                };
                let all = |from: usize| {
                    rest[from..]
                        .iter()
                        .map(Value::read)
                        .collect::<Result<Vec<_>, _>>()
                };
                match (tag, rest.len()) {
                    ("List", 1) => Value::Node(LIST, all(0)?),
                    ("Pair", 2) => Value::Node(PAIR, all(0)?),
                    ("node", n) if n >= 1 => Value::Node(rest[0].number()?, all(1)?),
                    ("nest", 3) => Value::Nest {
                        times: rest[0].number()?,
                        head: rest[1].number()?,
                        inner: one(2)?,
                    },
                    ("next", 1) => Value::Next(one(0)?),
                    ("thr", _) => Value::Through(all(0)?),
                    ("loop", 1) => Value::Loop(rest[0].number()?),
                    ("sel", 1) => Value::Select(one(0)?),
                    ("wrap", 1) => Value::Wrap(one(0)?),
                    ("checked", 1) => Value::Checked(rest[0].number()?),
                    ("asking", 1) => Value::Asking(rest[0].number()?),
                    ("whole", 2) => Value::Whole(rest[0].number()?, one(1)?),
                    ("settled", 1) => Value::Settled(one(0)?),
                    ("rounding", 1) => Value::Rounding(rest[0].number()?),
                    ("list", _) => Value::List(all(0)?),
                    ("nth", 2) => Value::Item(one(0)?, rest[1].number()?),
                    ("length", 1) => Value::Length(one(0)?),
                    ("decided", 1) => Value::Decided(one(0)?),
                    _ => return Err(format!("a value where `{e}` is")),
                }
            }
        })
    }
}

impl Condition {
    fn read(e: &Expression) -> Result<Condition, String> {
        match e.tagged()? {
            ("=", [a, b]) => Ok(Condition::Equal(Value::read(a)?, Value::read(b)?)),
            ("hole?", [a]) => Ok(Condition::IsHole(Value::read(a)?)),
            _ => Err(format!("a condition where `{e}` is")),
        }
    }
}

fn codes(e: &Expression) -> Result<Vec<u32>, String> {
    e.list()?.iter().map(Expression::number).collect()
}

impl Run {
    fn read(e: &Expression) -> Result<Run, String> {
        let (tag, rest) = e.tagged()?;
        let run = |x: &Expression| Run::read(x).map(Box::new);
        let value = Value::read;
        let pattern = Pattern::read;
        Ok(match (tag, rest) {
            ("ret", [v]) => Run::Answer(value(v)?),
            ("refuse", [v]) => Run::Refuse(value(v)?),
            ("taken-back", []) => Run::TakenBack,
            ("give", [r]) => Run::Give(r.word()?.to_string()),
            ("tell", [x, v, k]) => Run::Tell {
                hole: value(x)?,
                value: value(v)?,
                then: run(k)?,
            },
            ("head", [x, h, k]) => Run::Head {
                hole: value(x)?,
                head: pattern(h)?,
                then: run(k)?,
            },
            ("parts", [x, ps, k]) => Run::Parts {
                hole: value(x)?,
                parts: pattern(ps)?,
                then: run(k)?,
            },
            ("settled", [x, v, found, open]) => Run::Settled {
                hole: value(x)?,
                value: pattern(v)?,
                found: run(found)?,
                open: run(open)?,
            },
            ("known-by", [c, body, v, found, open]) => Run::KnownBy {
                code: c.number()?,
                body: run(body)?,
                value: pattern(v)?,
                found: run(found)?,
                open: run(open)?,
            },
            ("hole", [c, args, x, k]) => Run::Hole {
                code: c.number()?,
                arguments: value(args)?,
                hole: pattern(x)?,
                then: run(k)?,
            },
            ("holes", [site, args, names, k]) => Run::Holes {
                site: site.number()?,
                arguments: value(args)?,
                holes: names
                    .list()?
                    .iter()
                    .map(pattern)
                    .collect::<Result<_, _>>()?,
                then: run(k)?,
            },
            ("giving", [names, cs, k]) => {
                let names = names.list()?;
                Run::Holes {
                    site: 0,
                    arguments: Value::List(Vec::new()),
                    holes: names.iter().map(pattern).collect::<Result<_, _>>()?,
                    then: Box::new(Run::Check {
                        codes: codes(cs)?,
                        arguments: Value::List(names.iter().map(value).collect::<Result<_, _>>()?),
                        then: run(k)?,
                    }),
                }
            }
            ("check", [c, args, k]) => Run::Check {
                codes: vec![c.number()?],
                arguments: value(args)?,
                then: run(k)?,
            },
            ("checks", [cs, args, k]) => Run::Check {
                codes: codes(cs)?,
                arguments: value(args)?,
                then: run(k)?,
            },
            ("make-decided", [args, d, k]) => Run::MakeDecided {
                arguments: value(args)?,
                decided: pattern(d)?,
                then: run(k)?,
            },
            ("decide", [d, v, k]) => Run::Decide {
                decided: value(d)?,
                value: value(v)?,
                then: run(k)?,
            },
            ("bound", [d, v, k]) => Run::Bound {
                decided: value(d)?,
                value: pattern(v)?,
                then: run(k)?,
            },
            ("as-decided", [v, d, yes, no]) => Run::AsDecided {
                value: value(v)?,
                decided: pattern(d)?,
                yes: run(yes)?,
                no: run(no)?,
            },
            ("attempt", [body, v, ok, d, no]) => Run::Attempt {
                body: run(body)?,
                answer: pattern(v)?,
                kept: run(ok)?,
                refusal: pattern(d)?,
                failed: run(no)?,
            },
            ("try", [body]) => Run::Try(run(body)?),
            ("asks", [q, args, v, k]) => Run::Asks {
                question: q.number()?,
                arguments: value(args)?,
                answer: pattern(v)?,
                then: run(k)?,
            },
            ("ruled", [q, args, v, ok, r, other]) => Run::Ruled {
                question: q.number()?,
                arguments: value(args)?,
                answer: pattern(v)?,
                answered: run(ok)?,
                result: pattern(r)?,
                other: run(other)?,
            },
            ("fact-tell", [f, v, k]) => Run::TellFact {
                fact: f.number()?,
                value: value(v)?,
                then: run(k)?,
            },
            ("fact-at-least", [f, v, k]) => Run::AtLeast {
                fact: f.number()?,
                value: value(v)?,
                then: run(k)?,
            },
            ("fact-final", [f, v, k]) => Run::FinalValue {
                fact: f.number()?,
                value: pattern(v)?,
                then: run(k)?,
            },
            ("fact-whole", [f, v, k]) => Run::WholeValue {
                fact: f.number()?,
                value: pattern(v)?,
                then: run(k)?,
            },
            ("if", [c, yes, no]) => Run::If {
                condition: Condition::read(c)?,
                yes: run(yes)?,
                no: run(no)?,
            },
            ("let", [p, v, k]) => Run::Let {
                pattern: pattern(p)?,
                value: value(v)?,
                then: run(k)?,
            },
            ("case", [v, h, ps, yes, no]) => Run::Case {
                value: value(v)?,
                head: pattern(h)?,
                parts: pattern(ps)?,
                yes: run(yes)?,
                no: run(no)?,
            },
            _ => return Err(format!("a verb where `{e}` is")),
        })
    }
}

// ------------------------------------------------------------ the model

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Verdict {
    Answer(Term),
    /// The engine's refusal.
    Refused,
    /// The rule's refusal, with its value.
    RefusedBy(Term),
    Undecided,
}

/// A hole and the value it is settled at, `None` where it leads to none.
pub type Settled = (HoleName, Option<Term>);

/// A fault of the rules, by its name, and for a fact frozen that moved
/// (`FedBack`), its number: a hole frozen never moves.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Faulted {
    pub name: String,
    pub moved: Option<u32>,
}

impl Faulted {
    /// `(fault NAME)`, or `(fault FedBack (fact F))`.
    fn read(e: &Expression) -> Result<Faulted, String> {
        let (_, parts) = e.tagged()?;
        let (name, moved) = match parts {
            [name] => (name, None),
            [name, moved] => (
                name,
                Some(match moved.tagged()? {
                    ("fact", [fact]) => fact.number()?,
                    _ => return Err(format!("a fact moved where `{moved}` is")),
                }),
            ),
            _ => return Err(format!("a fault where `{e}` is")),
        };
        Ok(Faulted {
            name: name.word()?.to_string(),
            moved,
        })
    }
}

/// What every order ends with.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Ending {
    Fault(Faulted),
    Ends {
        verdicts: Vec<(u32, Verdict)>,
        /// Each hole Root made.
        settled: Vec<Settled>,
        /// Each fact Root holds.
        facts: Vec<(u32, Term)>,
    },
}

/// What a conflict met (Engine.v, `met`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Met {
    Clash(u32),
    Unequal,
    Unmet,
    Cycle,
    Stuck,
    /// A choice whose run found no answer: its code and arguments.
    Unanswered(u32, Vec<Term>),
    GivenUp,
}

/// A root of the explanation: what it met, and the statement of each
/// place it rests on, `None` for a run of no place.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Root {
    pub met: Met,
    pub places: Vec<Option<u32>>,
}

impl Root {
    fn read(e: &Expression) -> Result<Root, String> {
        let [met, places] = e.list()? else {
            return Err(format!("a root where `{e}` is"));
        };
        let met = match met {
            Expression::Word(w) => match w.as_str() {
                "unequal" => Met::Unequal,
                "unmet" => Met::Unmet,
                "cycle" => Met::Cycle,
                "stuck" => Met::Stuck,
                "given-up" => Met::GivenUp,
                _ => return Err(format!("a conflict where `{met}` is")),
            },
            Expression::List(_) => match met.tagged()? {
                ("clash", [fact]) => Met::Clash(fact.number()?),
                ("unanswered", [action]) => match action.list()? {
                    [code, arguments @ ..] => Met::Unanswered(
                        code.number()?,
                        arguments.iter().map(Term::read).collect::<Result<_, _>>()?,
                    ),
                    [] => return Err(format!("an action where `{action}` is")),
                },
                _ => return Err(format!("a conflict where `{met}` is")),
            },
        };
        let places = places
            .list()?
            .iter()
            .map(|p| match p.word()? {
                "-" => Ok(None),
                _ => p.number().map(Some),
            })
            .collect::<Result<_, String>>()?;
        Ok(Root { met, places })
    }
}

/// What the explanation of one block comes to: the roots of its own
/// work, and its error's candidates, the roots at the least place, of
/// which the order by structure takes one. A block that answers has none.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Explained {
    pub roots: Vec<Root>,
    pub error: Vec<Root>,
}

/// What the explanation comes to: each block's, or the fault it ends at.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Explanation {
    Blocks(Vec<(u32, Explained)>),
    Fault(Faulted),
}

/// The counts over the states every order reaches (`README.md`).
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Counts {
    pub states: u32,
    pub meetings: u32,
    pub equations: u32,
    pub parts: u32,
    pub barriers: u32,
}

/// What the model says of a program.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Model {
    pub ending: Ending,
    /// What each block that answers left with.
    pub left: Vec<(u32, Vec<Settled>)>,
    pub explanation: Explanation,
    pub counts: Counts,
}

/// The explanation of `block`, made where none is yet.
fn explained_block(explained: &mut Vec<(u32, Explained)>, block: u32) -> &mut Explained {
    let at = match explained.iter().position(|(b, _)| *b == block) {
        Some(at) => at,
        None => {
            explained.push((block, Explained::default()));
            explained.len() - 1
        }
    };
    &mut explained[at].1
}

fn settled(e: &Expression) -> Result<Settled, String> {
    match e.tagged()? {
        ("settled", [hole, value]) => Ok((
            HoleName::read(hole)?,
            match value {
                Expression::Word(w) if w == "open" => None,
                _ => Some(Term::read(value)?),
            },
        )),
        _ => Err(format!("a settled hole where `{e}` is")),
    }
}

impl Model {
    pub fn read(text: &str) -> Result<Model, String> {
        let mut fault = None;
        let mut verdicts = Vec::new();
        let mut settled_holes = Vec::new();
        let mut facts = Vec::new();
        let mut left = Vec::new();
        let mut explained: Vec<(u32, Explained)> = Vec::new();
        let mut fault_explained = None;
        let mut counts = Counts::default();
        for e in expressions(text)? {
            match e.tagged()? {
                ("fault", _) => fault = Some(Faulted::read(&e)?),
                ("block", [b, verdict]) => verdicts.push((
                    b.number()?,
                    match verdict {
                        Expression::Word(w) if w == "refused" => Verdict::Refused,
                        Expression::Word(w) if w == "undecided" => Verdict::Undecided,
                        _ => match verdict.tagged()? {
                            ("answer", [v]) => Verdict::Answer(Term::read(v)?),
                            ("refused-by", [v]) => Verdict::RefusedBy(Term::read(v)?),
                            _ => return Err(format!("a verdict where `{verdict}` is")),
                        },
                    },
                )),
                ("settled", _) => settled_holes.push(settled(&e)?),
                ("fact", [f, v]) => facts.push((f.number()?, Term::read(v)?)),
                ("left", [b, holes @ ..]) => left.push((
                    b.number()?,
                    holes.iter().map(settled).collect::<Result<_, _>>()?,
                )),
                ("explanation", [only]) if only.tagged().is_ok_and(|(tag, _)| tag == "fault") => {
                    fault_explained = Some(Faulted::read(only)?);
                }
                ("explanation", [block, roots @ ..]) => {
                    explained_block(&mut explained, block.number()?).roots =
                        roots.iter().map(Root::read).collect::<Result<_, _>>()?
                }
                ("error", [block, roots @ ..]) => {
                    explained_block(&mut explained, block.number()?).error =
                        roots.iter().map(Root::read).collect::<Result<_, _>>()?
                }
                ("states", [n]) => counts.states = n.number()?,
                ("meetings", [n]) => counts.meetings = n.number()?,
                ("equations", [n]) => counts.equations = n.number()?,
                ("parts", [n]) => counts.parts = n.number()?,
                ("barriers", [n]) => counts.barriers = n.number()?,
                _ => return Err(format!("a line of a model where `{e}` is")),
            }
        }
        Ok(Model {
            ending: match fault {
                Some(faulted) => Ending::Fault(faulted),
                None => Ending::Ends {
                    verdicts,
                    settled: settled_holes,
                    facts,
                },
            },
            left,
            explanation: match fault_explained {
                Some(faulted) => Explanation::Fault(faulted),
                None if explained.is_empty() => {
                    return Err("a model with no explanation".to_string());
                }
                None => Explanation::Blocks(explained),
            },
            counts,
        })
    }
}

// ------------------------------------------------------------ the files

/// The folder of the reference.
pub fn folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/reference")
}

/// Every file under `dir` with the extension, by its path under `dir`,
/// in the order of the paths.
pub fn files(dir: &Path, extension: &str) -> Vec<PathBuf> {
    let mut found = Vec::new();
    let mut folders = vec![PathBuf::new()];
    while let Some(relative) = folders.pop() {
        let Ok(entries) = std::fs::read_dir(dir.join(&relative)) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = relative.join(entry.file_name());
            if entry.file_type().is_ok_and(|t| t.is_dir()) {
                folders.push(path);
            } else if path.extension().is_some_and(|e| e == extension) {
                found.push(path);
            }
        }
    }
    found.sort();
    found
}

/// A program of the reference, named and drawn, with its model: by its
/// path, the program as read, and the model.
pub struct Case {
    pub path: PathBuf,
    pub program: Program,
    pub model: Model,
}

fn read(path: &Path) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}

/// Every program of the reference with its model, the named first, each
/// as `programs/` and `model/` hold it; an error names each file that
/// does not read, and each program with no model or model with no
/// program.
pub fn cases() -> Result<Vec<Case>, Vec<String>> {
    let root = folder();
    let programs = root.join("programs");
    let model = root.join("model");
    let mut errors = Vec::new();
    let mut cases = Vec::new();
    let named = files(&programs, "program")
        .into_iter()
        .map(|p| (programs.join(&p), p));
    let drawn = files(&model.join("drawn"), "program")
        .into_iter()
        .map(|p| (model.join("drawn").join(&p), Path::new("drawn").join(p)));
    for (file, path) in named.chain(drawn) {
        let program = read(&file).and_then(|text| Program::read(&text));
        let modelled =
            read(&model.join(path.with_extension("model"))).and_then(|text| Model::read(&text));
        match (program, modelled) {
            (Ok(program), Ok(model)) => cases.push(Case {
                path,
                program,
                model,
            }),
            (Err(e), _) | (_, Err(e)) => errors.push(format!("{}: {e}", path.display())),
        }
    }
    for path in files(&model, "model") {
        let program = if path.starts_with("drawn") {
            model.join(&path)
        } else {
            programs.join(&path)
        };
        if !program.with_extension("program").exists() {
            errors.push(format!("{}: a model with no program", path.display()));
        }
    }
    if errors.is_empty() {
        Ok(cases)
    } else {
        Err(errors)
    }
}
