//! Reading the corpus: one case a line, written by `wide.ml dump` as
//! S-expressions. A case is a system (the program of each question and
//! block) and how Machine.v ended it in every order.
//!
//! Time: O(the length of a line) to read it and to print it back.

use std::fmt;

/// An S-expression: a word or a list.
#[derive(Clone, PartialEq, Eq)]
pub enum Expression {
    Word(String),
    List(Vec<Expression>),
}

impl Expression {
    pub fn read(text: &str) -> Result<Expression, String> {
        let mut words = Words {
            text: text.as_bytes(),
            at: 0,
        };
        let expression = words.expression()?;
        words.skip_spaces();
        if words.at != words.text.len() {
            return Err(format!("text after the expression at {}", words.at));
        }
        Ok(expression)
    }

    fn list(&self) -> Result<&[Expression], String> {
        match self {
            Expression::List(items) => Ok(items),
            Expression::Word(word) => Err(format!("a list where `{word}` is")),
        }
    }

    fn word(&self) -> Result<&str, String> {
        match self {
            Expression::Word(word) => Ok(word),
            Expression::List(_) => Err(format!("a word where `{self}` is")),
        }
    }

    fn number(&self) -> Result<u32, String> {
        self.word()?
            .parse()
            .map_err(|_| format!("a number where `{self}` is"))
    }

    /// The list's head word and the rest.
    fn tagged(&self) -> Result<(&str, &[Expression]), String> {
        match self.list()? {
            [head, rest @ ..] => Ok((head.word()?, rest)),
            [] => Err("an empty list".to_string()),
        }
    }
}

impl fmt::Display for Expression {
    fn fmt(&self, formatter: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Expression::Word(word) => formatter.write_str(word),
            Expression::List(items) => {
                formatter.write_str("(")?;
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(" ")?;
                    }
                    write!(formatter, "{item}")?;
                }
                formatter.write_str(")")
            }
        }
    }
}

struct Words<'t> {
    text: &'t [u8],
    at: usize,
}

impl Words<'_> {
    fn skip_spaces(&mut self) {
        while self.at < self.text.len() && self.text[self.at] == b' ' {
            self.at += 1;
        }
    }

    /// A sequence is a loop: the lists open are a stack in memory, not on
    /// the thread's.
    fn expression(&mut self) -> Result<Expression, String> {
        let mut open: Vec<Vec<Expression>> = Vec::new();
        loop {
            self.skip_spaces();
            let Some(&byte) = self.text.get(self.at) else {
                return Err("the line ends inside a list".to_string());
            };
            let done = match byte {
                b'(' => {
                    self.at += 1;
                    open.push(Vec::new());
                    continue;
                }
                b')' => {
                    self.at += 1;
                    let items = open.pop().ok_or("a `)` that closes nothing")?;
                    Expression::List(items)
                }
                _ => {
                    let start = self.at;
                    while self.at < self.text.len()
                        && !matches!(self.text[self.at], b' ' | b'(' | b')')
                    {
                        self.at += 1;
                    }
                    let word = std::str::from_utf8(&self.text[start..self.at])
                        .map_err(|error| error.to_string())?;
                    Expression::Word(word.to_string())
                }
            };
            match open.last_mut() {
                Some(items) => items.push(done),
                None => return Ok(done),
            }
        }
    }
}

/// A value a program names: a literal, what its `index`-th latest ask
/// gave, a head over arguments, or an argument of the term whose code a
/// latest ask gave (lang.ml `value`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Value {
    Literal(u32),
    Latest(u32),
    Term(u32, Vec<Value>),
    Part(u32, u32),
    /// An argument of the term a latest ask gave itself (lang.ml `Arg`).
    Arg(u32, u32),
}

/// A fact a program names (lang.ml `fact_e`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Fact {
    /// A block's fact, by the block's index and its number.
    Owned { block: u32, number: u32 },
    /// The cell a latest ask gave.
    Cell(u32),
    /// The cell whose code, plus one, a latest ask gave (`ValueAt` of a
    /// defined variable reads a value's code).
    Coded(u32),
    /// The cell a value is.
    Named(Value),
}

/// What a program asks (lang.ml `question_e`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Question {
    Final(Fact),
    AtLeast(Fact, Value),
    Hole,
    Name,
    Ruled(u32),
    Depth,
    InForce,
    ValueAt,
    RuledOnSlot(u32),
    /// A question asked on the view of the variable at a level.
    RuledAt(u32, u32),
    /// Whether any of the holes is filled (lang.ml `QAnyFilled`).
    AnyFilled(Vec<Value>),
    /// The value a hole is settled at (lang.ml `QSettled`).
    Settled(Value),
    /// What a hole leads to now, or that it is open (lang.ml `QAsItIs`).
    AsItIs(Value),
    /// Every value of a hole's class (lang.ml `QEach`).
    Each(Value),
    /// The hole a description names: its code, from `MADE`, and the
    /// values (lang.ml `QMade`).
    Made(u32, Vec<Value>),
    /// A hole its maker decides, bound to a value by its rule (lang.ml
    /// `QDecide`).
    Decide(Value, Value),
}

/// How a put changes the scope (lang.ml `put_e`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Change {
    Bind,
    Context,
}

/// A program of the search (lang.ml `p`). A branch that goes on from an
/// answer has it as its latest value.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Program {
    Answer(u32),
    Refused,
    Refuse(u32),
    Ask(Question, Box<Program>, Box<Program>),
    Tell(Fact, Value, Box<Program>),
    Check(u32, Value, Box<Program>),
    CheckOnSlot(u32, Value, Box<Program>),
    Attempt(Box<Program>, Box<Program>, Box<Program>),
    Define(Value, Box<Program>, Box<Program>),
    Put(Change, Box<Program>, Box<Program>),
    /// An answer, or a refusal, that carries a value.
    Give(Value),
    RefuseOf(Value),
    /// Where two values are one, the first; else the second.
    Same(Value, Value, Box<Program>, Box<Program>),
    /// A check on the view of the variable at a level.
    CheckAt(u32, u32, Value, Box<Program>),
    /// A body with a value in slot 0 of its scope; then one way on its
    /// answer, another on its refusal.
    DefineOr(Value, Box<Program>, Box<Program>, Box<Program>),
}

/// What a block ended with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Verdict {
    Answer(u32),
    Refused,
    Open,
}

/// One line of the corpus.
pub struct Case {
    pub rules: Vec<(u32, Program)>,
    pub verdicts: Vec<(u32, Verdict)>,
    /// Each block's fact in Root and its value, as written.
    pub owned: Vec<Expression>,
    /// The facts each block waited on, or `None` where it follows the order.
    pub waited: Option<Vec<Expression>>,
    /// What each block's try met, or `None` where it follows the order.
    pub met: Option<Vec<Expression>>,
}

impl Case {
    pub fn read(line: &str) -> Result<Case, String> {
        let expression = Expression::read(line)?;
        let ("case", [system, verdicts, owned, waited, met]) = expression.tagged()? else {
            return Err("not a case".to_string());
        };
        let ("system", rules) = system.tagged()? else {
            return Err("no system".to_string());
        };
        let rules = rules
            .iter()
            .map(|rule| match rule.list()? {
                [key, program] => Ok((key.number()?, program_of(program)?)),
                _ => Err(format!("a rule is a key and a program: `{rule}`")),
            })
            .collect::<Result<_, String>>()?;
        let ("verdicts", verdicts) = verdicts.tagged()? else {
            return Err("no verdicts".to_string());
        };
        let verdicts = verdicts
            .iter()
            .map(verdict_of)
            .collect::<Result<_, String>>()?;
        let ("owned", owned) = owned.tagged()? else {
            return Err("no facts".to_string());
        };
        Ok(Case {
            rules,
            verdicts,
            owned: owned.to_vec(),
            waited: log_of(waited, "waited")?,
            met: log_of(met, "met")?,
        })
    }

    /// The verdicts, as the corpus writes them.
    pub fn verdicts_expression(&self) -> Vec<Expression> {
        let word = |text: &str| Expression::Word(text.to_string());
        self.verdicts
            .iter()
            .map(|(block, verdict)| match verdict {
                Verdict::Answer(value) => {
                    Expression::List(vec![number(*block), word("answer"), number(*value)])
                }
                Verdict::Refused => Expression::List(vec![number(*block), word("refused")]),
                Verdict::Open => Expression::List(vec![number(*block), word("open")]),
            })
            .collect()
    }

    /// The case written back as the corpus writes it.
    pub fn expression(&self) -> Expression {
        let word = |text: &str| Expression::Word(text.to_string());
        let tagged = |head: &str, items: Vec<Expression>| {
            Expression::List(std::iter::once(word(head)).chain(items).collect())
        };
        let log = |head: &str, items: &Option<Vec<Expression>>| match items {
            Some(items) => tagged(head, items.clone()),
            None => tagged(head, vec![word("varies")]),
        };
        let rules = self
            .rules
            .iter()
            .map(|(key, program)| Expression::List(vec![number(*key), program_expression(program)]))
            .collect();
        let verdicts = self
            .verdicts
            .iter()
            .map(|(block, verdict)| match verdict {
                Verdict::Answer(value) => {
                    Expression::List(vec![number(*block), word("answer"), number(*value)])
                }
                Verdict::Refused => Expression::List(vec![number(*block), word("refused")]),
                Verdict::Open => Expression::List(vec![number(*block), word("open")]),
            })
            .collect();
        tagged(
            "case",
            vec![
                tagged("system", rules),
                tagged("verdicts", verdicts),
                tagged("owned", self.owned.clone()),
                log("waited", &self.waited),
                log("met", &self.met),
            ],
        )
    }
}

fn number(value: u32) -> Expression {
    Expression::Word(value.to_string())
}

fn log_of(expression: &Expression, head: &str) -> Result<Option<Vec<Expression>>, String> {
    let (tag, items) = expression.tagged()?;
    if tag != head {
        return Err(format!("`{head}` where `{tag}` is"));
    }
    Ok(match items {
        [Expression::Word(word)] if word == "varies" => None,
        _ => Some(items.to_vec()),
    })
}

fn verdict_of(expression: &Expression) -> Result<(u32, Verdict), String> {
    match expression.list()? {
        [block, said] if said.word()? == "refused" => Ok((block.number()?, Verdict::Refused)),
        [block, said] if said.word()? == "open" => Ok((block.number()?, Verdict::Open)),
        [block, said, value] if said.word()? == "answer" => {
            Ok((block.number()?, Verdict::Answer(value.number()?)))
        }
        _ => Err(format!("not a verdict: `{expression}`")),
    }
}

fn value_of(expression: &Expression) -> Result<Value, String> {
    match expression.tagged()? {
        ("lit", [n]) => Ok(Value::Literal(n.number()?)),
        ("var", [i]) => Ok(Value::Latest(i.number()?)),
        ("term", [head, arguments @ ..]) => Ok(Value::Term(
            head.number()?,
            arguments.iter().map(value_of).collect::<Result<_, _>>()?,
        )),
        ("part", [i, j]) => Ok(Value::Part(i.number()?, j.number()?)),
        ("arg", [i, j]) => Ok(Value::Arg(i.number()?, j.number()?)),
        _ => Err(format!("not a value: `{expression}`")),
    }
}

fn fact_of(expression: &Expression) -> Result<Fact, String> {
    match expression.tagged()? {
        ("own", [block, number]) => Ok(Fact::Owned {
            block: block.number()?,
            number: number.number()?,
        }),
        ("cell", [i]) => Ok(Fact::Cell(i.number()?)),
        ("coded", [i]) => Ok(Fact::Coded(i.number()?)),
        ("named", [value]) => Ok(Fact::Named(value_of(value)?)),
        _ => Err(format!("not a fact: `{expression}`")),
    }
}

fn question_of(expression: &Expression) -> Result<Question, String> {
    if let Expression::Word(word) = expression {
        return match word.as_str() {
            "hole" => Ok(Question::Hole),
            "name" => Ok(Question::Name),
            "depth" => Ok(Question::Depth),
            "force" => Ok(Question::InForce),
            "value" => Ok(Question::ValueAt),
            _ => Err(format!("not a question: `{word}`")),
        };
    }
    match expression.tagged()? {
        ("final", [fact]) => Ok(Question::Final(fact_of(fact)?)),
        ("at-least", [fact, value]) => Ok(Question::AtLeast(fact_of(fact)?, value_of(value)?)),
        ("ruled", [kind]) => Ok(Question::Ruled(kind.number()?)),
        ("ruled-in", [kind]) => Ok(Question::RuledOnSlot(kind.number()?)),
        ("ruled-at", [kind, level]) => Ok(Question::RuledAt(kind.number()?, level.number()?)),
        ("any-filled", values) => Ok(Question::AnyFilled(
            values.iter().map(value_of).collect::<Result<_, _>>()?,
        )),
        ("settled", [value]) => Ok(Question::Settled(value_of(value)?)),
        ("as-it-is", [value]) => Ok(Question::AsItIs(value_of(value)?)),
        ("each", [value]) => Ok(Question::Each(value_of(value)?)),
        ("decide", [hole, value]) => Ok(Question::Decide(value_of(hole)?, value_of(value)?)),
        ("made", [kind, values @ ..]) => Ok(Question::Made(
            kind.number()?,
            values.iter().map(value_of).collect::<Result<_, _>>()?,
        )),
        _ => Err(format!("not a question: `{expression}`")),
    }
}

/// A program: a nesting as deep as the program, which the search keeps
/// to a handful of nodes.
pub fn program_of(expression: &Expression) -> Result<Program, String> {
    let boxed = |expression: &Expression| program_of(expression).map(Box::new);
    if let Expression::Word(word) = expression {
        return match word.as_str() {
            "refused" => Ok(Program::Refused),
            _ => Err(format!("not a program: `{word}`")),
        };
    }
    match expression.tagged()? {
        ("ok", [value]) => Ok(Program::Answer(value.number()?)),
        ("refuse", [data]) => Ok(Program::Refuse(data.number()?)),
        ("ask", [question, then, otherwise]) => Ok(Program::Ask(
            question_of(question)?,
            boxed(then)?,
            boxed(otherwise)?,
        )),
        ("tell", [fact, value, then]) => Ok(Program::Tell(
            fact_of(fact)?,
            value_of(value)?,
            boxed(then)?,
        )),
        ("check", [kind, value, then]) => Ok(Program::Check(
            kind.number()?,
            value_of(value)?,
            boxed(then)?,
        )),
        ("check-in", [kind, value, then]) => Ok(Program::CheckOnSlot(
            kind.number()?,
            value_of(value)?,
            boxed(then)?,
        )),
        ("attempt", [body, then, otherwise]) => Ok(Program::Attempt(
            boxed(body)?,
            boxed(then)?,
            boxed(otherwise)?,
        )),
        ("define", [value, body, then]) => Ok(Program::Define(
            value_of(value)?,
            boxed(body)?,
            boxed(then)?,
        )),
        ("put", [change, body, then]) => {
            let change = match change.word()? {
                "bind" => Change::Bind,
                "context" => Change::Context,
                other => return Err(format!("not a put: `{other}`")),
            };
            Ok(Program::Put(change, boxed(body)?, boxed(then)?))
        }
        ("give", [value]) => Ok(Program::Give(value_of(value)?)),
        ("refuse-of", [value]) => Ok(Program::RefuseOf(value_of(value)?)),
        ("same", [first, second, then, otherwise]) => Ok(Program::Same(
            value_of(first)?,
            value_of(second)?,
            boxed(then)?,
            boxed(otherwise)?,
        )),
        ("check-at", [kind, level, value, then]) => Ok(Program::CheckAt(
            kind.number()?,
            level.number()?,
            value_of(value)?,
            boxed(then)?,
        )),
        ("define-or", [value, body, then, otherwise]) => Ok(Program::DefineOr(
            value_of(value)?,
            boxed(body)?,
            boxed(then)?,
            boxed(otherwise)?,
        )),
        _ => Err(format!("not a program: `{expression}`")),
    }
}

fn value_expression(value: &Value) -> Expression {
    let word = |text: &str| Expression::Word(text.to_string());
    match value {
        Value::Literal(n) => Expression::List(vec![word("lit"), number(*n)]),
        Value::Latest(i) => Expression::List(vec![word("var"), number(*i)]),
        Value::Term(head, arguments) => Expression::List(
            [word("term"), number(*head)]
                .into_iter()
                .chain(arguments.iter().map(value_expression))
                .collect(),
        ),
        Value::Part(i, j) => Expression::List(vec![word("part"), number(*i), number(*j)]),
        Value::Arg(i, j) => Expression::List(vec![word("arg"), number(*i), number(*j)]),
    }
}

fn fact_expression(fact: &Fact) -> Expression {
    let word = |text: &str| Expression::Word(text.to_string());
    match fact {
        Fact::Owned { block, number: n } => {
            Expression::List(vec![word("own"), number(*block), number(*n)])
        }
        Fact::Cell(i) => Expression::List(vec![word("cell"), number(*i)]),
        Fact::Coded(i) => Expression::List(vec![word("coded"), number(*i)]),
        Fact::Named(value) => Expression::List(vec![word("named"), value_expression(value)]),
    }
}

fn question_expression(question: &Question) -> Expression {
    let word = |text: &str| Expression::Word(text.to_string());
    match question {
        Question::Final(fact) => Expression::List(vec![word("final"), fact_expression(fact)]),
        Question::AtLeast(fact, value) => Expression::List(vec![
            word("at-least"),
            fact_expression(fact),
            value_expression(value),
        ]),
        Question::Hole => word("hole"),
        Question::Name => word("name"),
        Question::Ruled(kind) => Expression::List(vec![word("ruled"), number(*kind)]),
        Question::Depth => word("depth"),
        Question::InForce => word("force"),
        Question::ValueAt => word("value"),
        Question::RuledOnSlot(kind) => Expression::List(vec![word("ruled-in"), number(*kind)]),
        Question::RuledAt(kind, level) => {
            Expression::List(vec![word("ruled-at"), number(*kind), number(*level)])
        }
        Question::AnyFilled(values) => Expression::List(
            std::iter::once(word("any-filled"))
                .chain(values.iter().map(value_expression))
                .collect(),
        ),
        Question::Settled(value) => {
            Expression::List(vec![word("settled"), value_expression(value)])
        }
        Question::AsItIs(value) => {
            Expression::List(vec![word("as-it-is"), value_expression(value)])
        }
        Question::Each(value) => Expression::List(vec![word("each"), value_expression(value)]),
        Question::Decide(hole, value) => Expression::List(vec![
            word("decide"),
            value_expression(hole),
            value_expression(value),
        ]),
        Question::Made(kind, values) => Expression::List(
            [word("made"), number(*kind)]
                .into_iter()
                .chain(values.iter().map(value_expression))
                .collect(),
        ),
    }
}

fn program_expression(program: &Program) -> Expression {
    let word = |text: &str| Expression::Word(text.to_string());
    let list = Expression::List;
    match program {
        Program::Answer(value) => list(vec![word("ok"), number(*value)]),
        Program::Refused => word("refused"),
        Program::Refuse(data) => list(vec![word("refuse"), number(*data)]),
        Program::Ask(question, then, otherwise) => list(vec![
            word("ask"),
            question_expression(question),
            program_expression(then),
            program_expression(otherwise),
        ]),
        Program::Tell(fact, value, then) => list(vec![
            word("tell"),
            fact_expression(fact),
            value_expression(value),
            program_expression(then),
        ]),
        Program::Check(kind, value, then) => list(vec![
            word("check"),
            number(*kind),
            value_expression(value),
            program_expression(then),
        ]),
        Program::CheckOnSlot(kind, value, then) => list(vec![
            word("check-in"),
            number(*kind),
            value_expression(value),
            program_expression(then),
        ]),
        Program::Attempt(body, then, otherwise) => list(vec![
            word("attempt"),
            program_expression(body),
            program_expression(then),
            program_expression(otherwise),
        ]),
        Program::Define(value, body, then) => list(vec![
            word("define"),
            value_expression(value),
            program_expression(body),
            program_expression(then),
        ]),
        Program::Put(change, body, then) => list(vec![
            word("put"),
            word(match change {
                Change::Bind => "bind",
                Change::Context => "context",
            }),
            program_expression(body),
            program_expression(then),
        ]),
        Program::Give(value) => list(vec![word("give"), value_expression(value)]),
        Program::RefuseOf(value) => list(vec![word("refuse-of"), value_expression(value)]),
        Program::Same(first, second, then, otherwise) => list(vec![
            word("same"),
            value_expression(first),
            value_expression(second),
            program_expression(then),
            program_expression(otherwise),
        ]),
        Program::CheckAt(kind, level, value, then) => list(vec![
            word("check-at"),
            number(*kind),
            number(*level),
            value_expression(value),
            program_expression(then),
        ]),
        Program::DefineOr(value, body, then, otherwise) => list(vec![
            word("define-or"),
            value_expression(value),
            program_expression(body),
            program_expression(then),
            program_expression(otherwise),
        ]),
    }
}
