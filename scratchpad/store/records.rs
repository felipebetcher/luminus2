//! Records: a type whose values are made of fields, each field of a type
//! that may mention the fields before it. A record type is a list of
//! types, walked by a loop.
//!
//! **The class of a record** is the join of the classes of its fields:
//! it holds what any field holds. A record may hold itself (`Chain` holds
//! a token and a `Chain`): its class is found from what the class assumes
//! of itself, the least, joined with what is found, until it changes no
//! more (`ClassOf::assumed`).
//!
//! **A declared type whose fields are told** one by one (`FieldsOf`) has
//! the class the fields told so far give, and the class rises as fields
//! are told: an answer that read the fields before is found again after.
//!
//! Time: a record is O(its fields) to type and to class; around a cycle,
//! once more for each rise of the class, at most two.

use crate::classes::{Class, ClassOf, Count, Counted, MarkedSort, TypeClass, class_by_head, class_of};
use crate::elaborator::{Elaborate, Elaborated, type_written};
use crate::engine::{App, Asked, Asks, Cell, Cx, Got, Kind, Language, Parts, Phase, Question, Rules, Stop, Term, Terms, Value, Waiting, cell, make, refuse};
use crate::program::{Program, function, lambda, named, sort};
use crate::typing::{BaseSort, Instance, Read, Type, Typed, joined, sort_of};

/// A record type: the type of each field, each under the fields before
/// it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Record<P: Phase> {
    pub fields: P::List,
}

/// `record [types]`, as it is written.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Fields<P: Phase> {
    pub fields: P::List,
}

impl<P: Phase> Kind<P> for Record<P> {
    const NAME: &'static str = "record";
    type In<Q: Phase> = Record<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Record<Q> {
        Record { fields: parts.list(self.fields) }
    }
}

impl<P: Phase> Kind<P> for Fields<P> {
    const NAME: &'static str = "record written";
    type In<Q: Phase> = Fields<Q>;
    fn map<Q: Phase>(self, parts: &mut impl Parts<P, Q>) -> Fields<Q> {
        Fields { fields: parts.list(self.fields) }
    }
}

/// The fields told so far of a declared type, each a type that mentions
/// no variable: they may grow.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct FieldsOf {
    pub block: Cell,
}

impl Question for FieldsOf {
    type Answer = Terms;
    type Subject = ();
    const NAME: &'static str = "fields of";
    const IMPROVES: bool = true;
    fn subject(&self) {}
    /// The fields told before, and those told now that are new.
    fn join(first: Terms, second: Terms) -> Got<Terms> {
        let mut fields = first.items().to_vec();
        fields.extend(second.items().iter().filter(|field| !first.items().contains(field)));
        Ok(Terms::of(&fields))
    }
}

// ------------------------------------------------------------------ rules

/// A record type is of the sort of the highest of its fields' types, each
/// typed with the fields before it open.
fn type_of_record<L: Language>(question: Type, record: Record<Term>, cx: &mut Cx<L>) -> Typed<Record<Asked<Type>>> {
    let fields = record.fields.items();
    let (asked, sort) = cx.sequence(|sequence| {
        let (mut asked, mut sort) = (Vec::with_capacity(fields.len()), None);
        for &field in fields {
            let typed = sort_of(sequence, question.of(field, None))?;
            let field_sort = typed.answer()?;
            sort = Some(match sort {
                None => field_sort,
                Some(sort) => joined(sequence, sort, field_sort)?,
            });
            let value = sequence.value(field);
            sequence.bind(value)?;
            asked.push(typed);
        }
        Ok((asked, sort))
    })?;
    let sort = match sort {
        Some(sort) => sort,
        None => {
            let empty = cx.value(question.of);
            cx.ask(BaseSort { of: empty })?
        }
    };
    Ok((Record { fields: Asks::of(asked) }, sort))
}

fn write_record<L: Language>(question: Elaborate, written: Fields<Term>, cx: &mut Cx<L>) -> Got<Elaborated> {
    let fields = written.fields.items();
    let (terms, sort) = cx.sequence(|sequence| {
        let (mut inner, mut terms, mut sort) = (question, Vec::with_capacity(fields.len()), None);
        for &field in fields {
            let (term, field_sort) = type_written(sequence, inner.of(field, None))?;
            sort = Some(match sort {
                None => field_sort,
                Some(sort) => joined(sequence, sort, field_sort)?,
            });
            let value = sequence.value(term);
            sequence.bind(value)?;
            inner = inner.named("")?;
            terms.push(term);
        }
        Ok((terms, sort))
    })?;
    let term = make(Record { fields: Terms::of(&terms) });
    let type_ = match sort {
        Some(sort) => sort,
        None => return Err(refuse("a record written with no field")),
    };
    Ok(Elaborated { term, type_ })
}

/// A record type holds no value used once where it stands: it is a type.
fn count_record<L: Language>(_: Count, _: Record<Term>, _: &mut Cx<L>) -> Got<Counted> {
    Ok(Counted::Nothing)
}

/// A record holds what any of its fields holds.
fn class_of_record<L: Language>(_: ClassOf, record: Record<Value>, cx: &mut Cx<L>) -> Got<TypeClass> {
    cx.sequence(|sequence| {
        let (mut class, mut variables) = (TypeClass::GHOST, Vec::with_capacity(record.fields.len()));
        for at in 0..record.fields.len() {
            let field = record.fields.given(at, &variables);
            class = <ClassOf as Question>::join(class, class_of(sequence, field)?)?;
            variables.push(sequence.bind(field)?);
        }
        Ok(class)
    })
}

/// A declared type whose fields are told holds what those told so far
/// hold; any other mention is classed by its head.
fn class_of_declared<L: Language>(question: ClassOf, read: Read<Value>, cx: &mut Cx<L>) -> Got<TypeClass> {
    let Some(declared) = read.definition.is::<Waiting>() else { return class_by_head(cx, question.type_) };
    let fields = match cx.ask(FieldsOf { block: declared.cell }) {
        Ok(fields) => fields,
        Err(Stop::Waits(_)) => return class_by_head(cx, question.type_),
        Err(stop) => return Err(stop),
    };
    let mut class = TypeClass::GHOST;
    for &field in fields.items() {
        let field = cx.value(field);
        class = <ClassOf as Question>::join(class, class_of(cx, field)?)?;
    }
    Ok(class)
}

/// Records in the kernel.
pub fn kernel<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.by_parts(type_of_record).answer(count_record).answer(class_of_record).answer(class_of_declared)
}

/// Records in the elaborator.
pub fn elaborator<L: Language>(app: App<L, impl Rules<L>>) -> App<L, impl Rules<L>> {
    app.answer(write_record).answer(class_of_record).answer(class_of_declared)
}

// ---------------------------------------------------------------- the cases

/// What the cases of records show.
pub fn cases<E: Language, K: Language>() {
    let mut program = Program::<E, K>::new();
    let marked = |class| make(MarkedSort { class, sort: sort() });
    let (word, token) = (|| named("Word"), || named("Token"));
    program.declare("Word", marked(Class::Free));
    program.declare("Token", marked(Class::Tracked));
    program.declare("word", word());
    let record = |fields: &[Term]| make(Fields { fields: Terms::of(fields) });
    println!();
    println!("== RECORDS: the class of a record joins its fields', also of a record that holds itself");
    program.block("Pair : Type = record [Word, Word]", "Pair", sort(), Some(record(&[word(), word()])));
    program.block("Chain : Type = record [Token, Chain]", "Chain", sort(), Some(record(&[token(), named("Chain")])));
    let keeps = |of: &'static str| function(&[("r", named(of))], word());
    program.block("keep_pair : function (r: Pair) -> Word = fn r. word", "keep_pair", keeps("Pair"), Some(lambda(&["r"], named("word"))));
    program.block("keep_chain : function (r: Chain) -> Word = fn r. word", "keep_chain", keeps("Chain"), Some(lambda(&["r"], named("word"))));

    println!("-- a declared type whose fields are told one by one: its class rises, and what read it before reads it again");
    program.declare("Bag", sort());
    let mention = |program: &mut Program<E, K>, name: &'static str| -> Term {
        let definition = Term::reference(program.cell(name));
        make(Read { definition, instance: make(Instance { under: Term::reference(cell(0)), site: cell(0) }) })
    };
    let bag = mention(&mut program, "Bag");
    let bag = program.kernel.value(bag);
    let fields = FieldsOf { block: program.cell("Bag") };
    let told = Terms::of(&[mention(&mut program, "Word")]);
    program.kernel.tell(fields, told).expect("a fact told");
    println!("Bag, told a field Word\n      -> its class is {:?}", program.kernel.ask(ClassOf { type_: bag }).ok());
    let told = Terms::of(&[mention(&mut program, "Token")]);
    program.kernel.tell(fields, told).expect("a fact told");
    println!("Bag, told a field Token more\n      -> its class is {:?}", program.kernel.ask(ClassOf { type_: bag }).ok());
}
