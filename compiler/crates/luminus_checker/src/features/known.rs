//! The names the rules know (`language/theory.md`, Conversion and
//! equality; `luminus_terms`, `Known`): a block states which of its
//! members are `Equal`, the `Natural`, `layout` and the rest, and every
//! feature that reads one reads the member as the shape its rule asks.
//! So each statement is checked once, where the block is admitted
//! (`StatedKnown`), against the one table from a known name to that
//! shape (`row`): any member of the shape may be stated, whatever its
//! name, and a wrong statement is refused with the kind it states
//! (`Wrong::KnownShape`). A member a known name names beside itself, as
//! `Equal` names its `Unit`, is a companion: the row asks which name it
//! is stated, and where the rule reads its shape too, that shape.
//!
//! **A shape** is the kind of declaration, a pattern for the declared
//! type, one for the type of each constructor in order, and for a
//! definition one for its body applied to its binders. A pattern reads a
//! value at its weak head: a sort, a binder by its level, the member
//! itself, a companion, a member stated some name or of some shape
//! (`Pattern::Shaped`, as `Layout` of `layout`), each applied, a function
//! type, a tuple type. Two types are compared by conversion with their
//! levels aside, since a shape is of the member at every level.
//!
//! What a row does not read is read by the feature whose rule needs it:
//! that an operation of a number system computes it, its types past its
//! companions (`Known::Operation`), by the feature of arithmetic; the laws
//! of a fraction type (`Known::FractionLaw`), read by decided arithmetic
//! (`reading.rs`, `stated_law`) once the row holds;
//! the class of the binders of an instruction on values, that each binder
//! of a static address is chosen at compile time, and the instance of a
//! judgment (`Known::Instruction`, `Known::StaticAddress`,
//! `Known::Instance`), by the feature of type properties.
//!
//! Time: O(the binders and the constructors of the member and of the
//! shapes it reaches), once for each member stated, beside evaluation.
//! Space: the companions of a row.

use luminus_rules::Root;
use luminus_rules::{Feature, Question, Refusal, Value as RuleValue, ValueId, rule};
use luminus_rules::{Values, waits};
use luminus_structures::Interned;
use luminus_terms::{
    Class, Declaration, Instruction, Judgment, Kind, Known, Member, MemoryFormer, NumberOf,
    Operation, Read, RepWord, Table, Target,
};

use crate::World;
use crate::convert::Comparison;
use crate::evaluate::Reader;
use crate::reading::stated_law;
use crate::values::{
    Elimination, Environment, Global, Head, Instance, Node, Refinements, Source, Value,
};
use crate::waiting::{Budget, driven};
use crate::world::{Clock, Context, Wrong};

pub struct KnownNames;
impl Feature for KnownNames {}

/// That a member of the block in work has the shape of the name it is
/// stated to be.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StatedKnown(pub Member);

impl RuleValue for StatedKnown {
    fn id(self) -> ValueId {
        (self.0.index() as u64).id()
    }
    fn of(id: ValueId) -> StatedKnown {
        StatedKnown(Member::of_index(u64::of(id) as usize))
    }
}

impl Question for StatedKnown {
    type Answer = ();
    type Owner = KnownNames;
    fn join(self, (): (), (): ()) -> Option<()> {
        Some(())
    }
}

#[rule]
pub(crate) fn stated_known<'w, 'b>(
    question: StatedKnown,
    world: &'w World<'b>,
) -> Result<(), Refusal> {
    let member = question.0;
    let Some(known) = world.block.known(member) else {
        return Ok(());
    };
    let reader = Reader {
        world,
        region: (),
        // The whole block declared and defined.
        clock: Clock {
            declared: u32::MAX,
            position: u32::MAX,
        },
        refinements: Refinements::NONE,
        context: Context::EMPTY,
        depth: 0,
    };
    let itself = Global {
        source: Source::Work,
        member,
    };
    let step = move |root: Root<'_, 'w>| {
        let region = root.region();
        root.begin(has_shape_stated(reader.in_run(region), itself, known))
    };
    let (_, holds) = driven(None, Budget::new(), step, world).await?;
    match holds {
        Ok(true) => Ok(()),
        Ok(false) => Err(world.member_fault(member, Wrong::KnownShape(known.kind()))),
        Err(wrong) => Err(world.member_fault(member, wrong)),
    }
}

/// Whether `itself`, stated `known`, has the shape of its row, and a law
/// of a fraction type says what it states, read by decided arithmetic
/// (`reading.rs`).
#[waits]
fn has_shape_stated<'w, 'b>(
    reader: Reader<'w, 'b>,
    itself: Global,
    known: Known,
) -> Result<bool, Wrong> {
    let Some(row) = reader.world.known_rows.of(known) else {
        return Ok(false);
    };
    let holds = holds(reader, itself, row).await?;
    match known {
        Known::FractionLaw { law, of } if holds => {
            let (fraction, _) = reader.global(itself.source, Instance::OWN, of, None);
            stated_law(reader, itself, law, fraction).await
        }
        _ => Ok(holds),
    }
}

/// Whether `itself` has the shape of `row`, the row of what it is
/// stated.
#[waits]
fn holds<'w, 'b, 'a>(reader: Reader<'w, 'b>, itself: Global, row: &'a Row) -> Result<bool, Wrong> {
    let companions = Values::new(run);
    for companion in &row.companions {
        let global = match *companion {
            Companion::Stated(target) => {
                reader.global(itself.source, Instance::OWN, target, None).0
            }
            Companion::Through(of, named) => {
                let of = companions.get(run, usize::from(of));
                let Some(target) = reader.known(of).and_then(named) else {
                    return Ok(false);
                };
                reader.global(of.source, Instance::OWN, target, None).0
            }
        };
        companions.push(run, global);
    }
    for (companion, name) in &row.names {
        let global = companions.get(run, usize::from(*companion));
        let Some(known) = reader.known(global) else {
            return Ok(false);
        };
        let holds = match *name {
            Name::Is(is) => is(known),
            Name::Naming(names, of) => names(known).is_some_and(|target| {
                reader.global(global.source, Instance::OWN, target, None).0
                    == companions.get(run, usize::from(of))
            }),
        };
        if !holds {
            return Ok(false);
        }
    }
    for at in 0..row.shapes.len() {
        let (whose, shape) = &row.shapes[at];
        let member = match whose {
            Whose::Itself => itself,
            Whose::Companion(index) => companions.get(run, usize::from(*index)),
        };
        if !has_shape(reader, companions, member, shape).await? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The rows of the table each name asks, made where a statement of it is
/// first checked: a row is what `row` makes of the name, and a check
/// that waits reads it where it is kept.
pub(crate) struct Rows(Interned<NamedRow>);

impl Rows {
    pub(crate) fn new() -> Rows {
        Rows(Interned::new())
    }

    /// The row of `known`; none where it is no name a member can be.
    fn of(&self, known: Known) -> Option<&Row> {
        let row = row(known)?;
        let handle = self.0.intern(NamedRow { known, row });
        Some(&self.0.get(handle).row)
    }
}

/// A row and the name it is the row of, which alone decides it: two are
/// one where their names are.
struct NamedRow {
    known: Known,
    row: Row,
}

impl PartialEq for NamedRow {
    fn eq(&self, other: &NamedRow) -> bool {
        self.known == other.known
    }
}

impl Eq for NamedRow {}

impl std::hash::Hash for NamedRow {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.known.hash(state);
    }
}

/// What a row of the table asks.
struct Row {
    /// The members the name names beside itself, by their place here.
    companions: Vec<Companion>,
    /// The name each of some companions is stated.
    names: Vec<(u8, Name)>,
    /// The shapes of the member and of companions the rules read.
    shapes: Vec<(Whose, Shape)>,
}

enum Companion {
    /// A member the name names.
    Stated(Target),
    /// A member the name of the companion at this place names.
    Through(u8, fn(Known) -> Option<Target>),
}

#[derive(Clone, Copy)]
enum Name {
    Is(fn(Known) -> bool),
    /// A name that names, through the function, the companion at this
    /// place.
    Naming(fn(Known) -> Option<Target>, u8),
}

enum Whose {
    Itself,
    Companion(u8),
}

/// What a member is declared as, its type, the type of each of its
/// constructors, and its body at its binders.
struct Shape {
    declared: Declared,
    type_: Pattern,
    constructors: Option<Vec<Pattern>>,
    body: Option<Pattern>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Declared {
    Any,
    External,
    Definition,
    /// A `type` of this many parameters.
    Former(u32),
}

/// A value at its weak head.
enum Pattern {
    Any,
    /// A sort: of any class, of none (`Type` written bare), or of one.
    Sort(Sorted),
    /// The variable bound at this level.
    Binder(u32),
    /// The member whose shape is read, applied.
    Own(Given),
    /// The companion at this place, applied.
    Named(u8, Given),
    /// A member stated a name that holds, applied.
    Stated(fn(Known) -> bool, Given),
    /// A member of the shape, applied.
    Shaped(Box<Shape>, Given),
    /// The constructor at this number of the companion at this place,
    /// alone.
    Constructor(u8, usize),
    /// A function type of these binders, and of more where `more`, to
    /// the result; of the kind that runs where `runs`.
    Function {
        binders: Vec<Pattern>,
        more: bool,
        runs: bool,
        result: Box<Pattern>,
    },
    /// A function type of this many binders, one of which is of the
    /// pattern, to the result.
    OneBinder {
        count: usize,
        of: Box<Pattern>,
        result: Box<Pattern>,
    },
    /// What a function type ends in past all its binders, or the value
    /// itself where it is none.
    Ends(Box<Pattern>),
    /// A tuple type whose last fields are these, of more before them
    /// where `more`.
    Tuple {
        last: Vec<Pattern>,
        more: bool,
    },
    /// A variable of this level applied.
    Applied(u32, Vec<Pattern>),
    /// The type of the binder at this place of the companion's type, at
    /// the variables of these levels before it.
    BinderOf {
        companion: u8,
        index: usize,
        given: Vec<u32>,
    },
    /// A function type whose binders are those of the companion's type,
    /// each of the type it states at the binders before it, to the
    /// result; the value itself where the companion's type has none.
    Over {
        companion: u8,
        result: Box<Pattern>,
    },
}

#[derive(Clone, Copy)]
enum Sorted {
    Any,
    Bare,
    Of(Class),
}

/// The arguments a member is applied to.
enum Given {
    Any,
    Exactly(Vec<Pattern>),
    /// The variables bound so far, in order.
    Bound,
}

use Pattern::{Any, Binder};

fn sort() -> Pattern {
    Pattern::Sort(Sorted::Any)
}

fn sort_of(class: Class) -> Pattern {
    Pattern::Sort(Sorted::Of(class))
}

fn function(binders: Vec<Pattern>, result: Pattern) -> Pattern {
    Pattern::Function {
        binders,
        more: false,
        runs: false,
        result: Box::new(result),
    }
}

fn own(given: Vec<Pattern>) -> Pattern {
    Pattern::Own(Given::Exactly(given))
}

fn named(companion: u8, given: Vec<Pattern>) -> Pattern {
    Pattern::Named(companion, Given::Exactly(given))
}

fn stated(is: fn(Known) -> bool, given: Vec<Pattern>) -> Pattern {
    Pattern::Stated(is, Given::Exactly(given))
}

fn stated_any(is: fn(Known) -> bool) -> Pattern {
    Pattern::Stated(is, Given::Any)
}

fn shaped(shape: Shape) -> Pattern {
    Pattern::Shaped(Box::new(shape), Given::Exactly(Vec::new()))
}

/// `function (a: T, b: T) -> proposition Type`, `T` at this level.
fn relation(on: u32) -> Pattern {
    function(vec![Binder(on), Binder(on)], sort_of(Class::Proposition))
}

fn declared(declared: Declared, type_: Pattern) -> Shape {
    Shape {
        declared,
        type_,
        constructors: None,
        body: None,
    }
}

/// A `type` of no binder whose constructors are these.
fn former(type_: Pattern, parameters: u32, constructors: Vec<Pattern>) -> Shape {
    Shape {
        declared: Declared::Former(parameters),
        type_,
        constructors: Some(constructors),
        body: None,
    }
}

/// A `type` of no binder whose constructors, that many, have no field.
fn enumeration(count: usize) -> Shape {
    former(Any, 0, (0..count).map(|_| own(vec![])).collect())
}

fn is_natural(known: Known) -> bool {
    known == Known::Natural
}

fn is_pointer(known: Known) -> bool {
    matches!(
        known,
        Known::Former {
            memory: Some(MemoryFormer::Pointer),
            ..
        }
    )
}

fn is_address(known: Known) -> bool {
    matches!(
        known,
        Known::Former {
            table: Some(Table::Address),
            ..
        }
    )
}

fn is_float(known: Known) -> bool {
    matches!(
        known,
        Known::Former {
            table: Some(Table::Float),
            ..
        }
    )
}

fn row_of(companions: Vec<Companion>, names: Vec<(u8, Name)>, shape: Shape) -> Row {
    Row {
        companions,
        names,
        shapes: vec![(Whose::Itself, shape)],
    }
}

fn alone(shape: Shape) -> Row {
    row_of(Vec::new(), Vec::new(), shape)
}

/// The table: what each known name asks of the member stated it. None
/// where the statement itself is no name a member can be.
#[expect(clippy::too_many_lines, reason = "the table, one row to a name")]
fn row(known: Known) -> Option<Row> {
    use Companion::Stated as Of;
    use Declared::{Definition, External};
    let external = |type_| declared(External, type_);
    Some(match known {
        Known::Unit => alone(former(sort_of(Class::Proposition), 0, vec![own(vec![])])),
        Known::Empty => alone(former(sort_of(Class::Proposition), 0, vec![])),
        Known::Equal { unit, empty } => row_of(
            vec![Of(unit), Of(empty)],
            vec![
                (0, Name::Is(|known| known == Known::Unit)),
                (1, Name::Is(|known| known == Known::Empty)),
            ],
            former(
                function(
                    vec![Pattern::Sort(Sorted::Bare), Binder(0), Binder(0)],
                    sort_of(Class::Proposition),
                ),
                2,
                vec![function(
                    vec![Any, Any],
                    own(vec![Binder(0), Binder(1), Binder(1)]),
                )],
            ),
        ),
        Known::Equivalent => {
            let parameters = || vec![Any, Any, Any];
            let at = |left: u32, right: u32| {
                own(vec![
                    Binder(0),
                    Binder(1),
                    Binder(2),
                    Binder(left),
                    Binder(right),
                ])
            };
            let constructor = |fields: Vec<Pattern>, result| {
                let mut binders = parameters();
                binders.extend(fields);
                function(binders, result)
            };
            alone(former(
                function(
                    vec![
                        Pattern::Sort(Sorted::Bare),
                        relation(0),
                        Any,
                        Binder(0),
                        Binder(0),
                    ],
                    sort_of(Class::Proposition),
                ),
                3,
                vec![
                    // A step of `Related`.
                    constructor(
                        vec![
                            Binder(0),
                            Binder(0),
                            Pattern::Applied(1, vec![Binder(3), Binder(4)]),
                        ],
                        at(3, 4),
                    ),
                    // The same value.
                    constructor(vec![Binder(0)], at(3, 3)),
                    // A step back.
                    constructor(vec![Binder(0), Binder(0), at(4, 3)], at(3, 4)),
                    // Two steps through a value.
                    constructor(
                        vec![Binder(0), Binder(0), Binder(0), at(3, 4), at(4, 5)],
                        at(3, 5),
                    ),
                ],
            ))
        }
        Known::Quotient { equivalent } => row_of(
            vec![Of(equivalent)],
            vec![(0, Name::Is(|known| known == Known::Equivalent))],
            former(
                function(
                    vec![
                        Pattern::Sort(Sorted::Bare),
                        relation(0),
                        // The `objective` of the two is of one type: a row
                        // of `Equal` hands the one to the other.
                        Pattern::BinderOf {
                            companion: 0,
                            index: 2,
                            given: vec![0, 1],
                        },
                    ],
                    sort(),
                ),
                3,
                vec![function(
                    vec![Any, Any, Any, Binder(0)],
                    own(vec![Binder(0), Binder(1), Binder(2)]),
                )],
            ),
        ),
        // `NoSize` and `Plain` are definitions the judgment proves; the
        // others are names only the judgment proves.
        Known::Judged(Judgment::Depth) => return None,
        Known::Judged(judgment) => alone(declared(
            match judgment {
                Judgment::NoSize | Judgment::Plain => Definition,
                _ => External,
            },
            function(vec![sort()], sort()),
        )),
        Known::Former {
            table,
            memory,
            cells,
        } => {
            // The cells are stated of the `Array` alone, and always.
            let (companions, names) = match (table, cells) {
                (Some(Table::Array), Some([list, content])) => (
                    vec![Of(list), Of(content)],
                    vec![
                        (0, Name::Is(|known| known == Known::List)),
                        (1, Name::Is(|known| known == Known::Content)),
                    ],
                ),
                (Some(Table::Array), None) | (_, Some(_)) => return None,
                (_, None) => (Vec::new(), Vec::new()),
            };
            let laid = match table {
                None => Pattern::Ends(Box::new(sort())),
                Some(Table::Byte) => sort(),
                Some(Table::Address | Table::Unaligned) => function(vec![sort()], sort()),
                Some(Table::Array) => function(vec![sort(), stated(is_natural, vec![])], sort()),
                Some(Table::Float) => function(vec![shaped(enumeration(2))], sort()),
            };
            let mut shapes = vec![(Whose::Itself, external(laid))];
            if let Some(memory) = memory {
                let cell = |more: Vec<Pattern>| {
                    let mut binders = vec![
                        sort(),
                        stated(is_pointer, vec![Binder(0)]),
                        stated(|known| known == Known::Content, vec![Binder(0)]),
                        stated(|known| known == Known::Part, vec![]),
                    ];
                    binders.extend(more);
                    function(binders, sort_of(Class::Tracked))
                };
                let type_ = match memory {
                    MemoryFormer::Pointer => function(vec![sort()], Any),
                    MemoryFormer::Access => cell(vec![]),
                    MemoryFormer::Shell => cell(vec![Any, Any]),
                };
                shapes.push((Whose::Itself, declared(Declared::Any, type_)));
            }
            Row {
                companions,
                names,
                shapes,
            }
        }
        Known::Allocates => {
            // `Option`: of one parameter, the first constructor of no
            // field and the second of one.
            let option = former(
                Any,
                1,
                vec![function(vec![Any], Any), function(vec![Any, Any], Any)],
            );
            alone(external(Pattern::Ends(Box::new(Pattern::Tuple {
                last: vec![Pattern::Shaped(Box::new(option), Given::Any)],
                more: true,
            }))))
        }
        Known::StaticAddress => alone(external(Pattern::Function {
            binders: vec![Any],
            more: true,
            runs: true,
            result: Box::new(Any),
        })),
        Known::AddressAtOffset => alone(external(Pattern::Ends(Box::new(stated_any(is_pointer))))),
        Known::Outer => alone(external(function(
            vec![
                Any,
                stated(is_pointer, vec![Binder(0)]),
                stated(is_pointer, vec![Binder(0)]),
                Any,
            ],
            stated(is_pointer, vec![Binder(0)]),
        ))),
        Known::Packing { packs, unaligned } => {
            let unaligned_at = || named(0, vec![Binder(0)]);
            let type_ = match packs {
                true => function(vec![Any, Binder(0)], unaligned_at()),
                false => function(vec![Any, unaligned_at()], Binder(0)),
            };
            row_of(
                vec![Of(unaligned)],
                vec![(
                    0,
                    Name::Is(|known| {
                        matches!(
                            known,
                            Known::Former {
                                table: Some(Table::Unaligned),
                                ..
                            }
                        )
                    }),
                )],
                external(type_),
            )
        }
        Known::FromBits { bits_of } => row_of(
            vec![Of(bits_of)],
            vec![(
                0,
                Name::Is(|known| {
                    matches!(
                        known,
                        Known::NumberOf {
                            number: NumberOf::Bits,
                            ..
                        }
                    )
                }),
            )],
            external(function(
                vec![
                    Any,
                    stated_any(|known| matches!(known, Known::FixedInteger { .. })),
                ],
                Pattern::Tuple {
                    last: vec![stated_any(is_float), Any],
                    more: false,
                },
            )),
        ),
        Known::Layout => alone(external(function(vec![sort()], shaped(layout())))),
        Known::Rep { layout } => row_of(
            vec![Of(layout)],
            vec![(0, Name::Is(|known| known == Known::Layout))],
            external(function(vec![sort(), Binder(0)], Any)),
        ),
        Known::RepWord { word, rep } => {
            let count = match word {
                RepWord::Integer => 3,
                RepWord::Cells | RepWord::Address => 2,
            };
            row_of(
                vec![Of(rep)],
                vec![(0, Name::Is(|known| matches!(known, Known::Rep { .. })))],
                declared(Definition, function((0..count).map(|_| Any).collect(), Any)),
            )
        }
        Known::Computes { equal } => row_of(
            vec![Of(equal)],
            vec![(0, Name::Is(|known| matches!(known, Known::Equal { .. })))],
            Shape {
                declared: Definition,
                type_: function(vec![Any, Any, Any], sort_of(Class::Proposition)),
                constructors: None,
                // A proof of it is a proof that its last two arguments
                // are equal, which a rule of computation reads.
                body: Some(named(0, vec![Binder(0), Binder(1), Binder(2)])),
            },
        ),
        Known::Gives => alone(Shape {
            declared: Definition,
            type_: function(vec![sort()], sort()),
            constructors: None,
            body: Some(Binder(0)),
        }),
        Known::Depth { natural } => row_of(
            vec![Of(natural)],
            vec![(0, Name::Is(is_natural))],
            external(function(vec![sort()], named(0, vec![]))),
        ),
        Known::Nodes { natural } => row_of(
            vec![Of(natural)],
            vec![(0, Name::Is(is_natural))],
            external(function(vec![sort(), Binder(0)], named(0, vec![]))),
        ),
        Known::Natural => alone(former(
            sort(),
            0,
            vec![own(vec![]), function(vec![own(vec![])], own(vec![]))],
        )),
        Known::Integer { natural } => {
            let constructor = || function(vec![named(0, vec![])], own(vec![]));
            row_of(
                vec![Of(natural)],
                vec![(0, Name::Is(is_natural))],
                former(sort(), 0, vec![constructor(), constructor()]),
            )
        }
        Known::List => alone(former(
            function(vec![sort()], sort()),
            1,
            vec![
                function(vec![Any], own(vec![Binder(0)])),
                function(
                    vec![Any, Binder(0), own(vec![Binder(0)])],
                    own(vec![Binder(0)]),
                ),
            ],
        )),
        Known::Content => alone(former(
            function(vec![sort()], sort()),
            1,
            vec![
                function(vec![Any], own(vec![Binder(0)])),
                function(vec![Any, Binder(0)], own(vec![Binder(0)])),
            ],
        )),
        Known::ArrayLength => alone(external(function(
            vec![
                sort(),
                stated(is_natural, vec![]),
                stated(
                    |known| {
                        matches!(
                            known,
                            Known::Former {
                                table: Some(Table::Array),
                                ..
                            }
                        )
                    },
                    vec![Binder(0), Binder(1)],
                ),
            ],
            stated(
                |known| matches!(known, Known::Equal { .. }),
                vec![stated(is_natural, vec![]), Any, Binder(1)],
            ),
        ))),
        Known::Frame => alone(external(function(
            vec![sort(), stated(is_address, vec![Binder(0)])],
            sort_of(Class::Tracked),
        ))),
        Known::EndCell => alone(external(Pattern::OneBinder {
            count: 4,
            of: Box::new(stated_any(|known| known == Known::Frame)),
            result: Box::new(stated(|known| known == Known::Unit, vec![])),
        })),
        Known::Held => alone(external(Any)),
        Known::Opened => {
            // The kinds of an invariant: `.Atomic`, `.Local(thread)` and
            // `.Sequential(cells)`.
            let kind = former(
                Any,
                0,
                vec![
                    own(vec![]),
                    function(vec![Any], own(vec![])),
                    function(vec![stated_any(|known| known == Known::List)], own(vec![])),
                ],
            );
            alone(external(Pattern::Function {
                binders: vec![Any, shaped(kind)],
                more: true,
                runs: false,
                result: Box::new(sort_of(Class::Tracked)),
            }))
        }
        Known::Instruction(instruction) => {
            let binders = match instruction {
                Instruction::Value | Instruction::Atomic => Vec::new(),
                Instruction::Sequential { at } => {
                    let mut binders: Vec<Pattern> = (0..at).map(|_| Any).collect();
                    binders.push(stated_any(is_address));
                    binders
                }
            };
            alone(external(Pattern::Function {
                binders,
                more: true,
                runs: true,
                result: Box::new(Any),
            }))
        }
        Known::Sign => alone(enumeration(2)),
        Known::Width => alone(enumeration(4)),
        Known::FixedInteger { sign, width } => row_of(
            vec![Of(sign), Of(width)],
            vec![
                (0, Name::Is(|known| known == Known::Sign)),
                (1, Name::Is(|known| known == Known::Width)),
            ],
            external(function(vec![named(0, vec![]), named(1, vec![])], sort())),
        ),
        Known::Part | Known::Rational => alone(Shape {
            declared: Declared::Former(0),
            type_: sort(),
            constructors: None,
            body: None,
        }),
        Known::Fraction {
            of,
            top,
            bottom,
            signed,
        } => {
            let number = |signed: bool| match signed {
                true => stated(|known| matches!(known, Known::Integer { .. }), vec![]),
                false => stated(is_natural, vec![]),
            };
            let fraction = || named(0, vec![]);
            Row {
                companions: vec![Of(of), Of(top), Of(bottom)],
                names: Vec::new(),
                shapes: vec![
                    (
                        Whose::Itself,
                        declared(
                            Declared::Any,
                            function(vec![number(signed), number(false)], fraction()),
                        ),
                    ),
                    (
                        Whose::Companion(0),
                        Shape {
                            declared: Declared::Former(0),
                            type_: sort(),
                            constructors: None,
                            body: None,
                        },
                    ),
                    (
                        Whose::Companion(1),
                        declared(Declared::Any, function(vec![fraction()], number(signed))),
                    ),
                    (
                        Whose::Companion(2),
                        declared(Declared::Any, function(vec![fraction()], number(false))),
                    ),
                ],
            }
        }
        Known::FractionLaw { of, .. } => row_of(
            vec![Of(of)],
            vec![(0, Name::Is(|known| matches!(known, Known::Fraction { .. })))],
            declared(Declared::Any, Any),
        ),
        Known::Operation { operation, of } => {
            let system = |known| {
                matches!(
                    known,
                    Known::Natural | Known::Integer { .. } | Known::Fraction { .. }
                )
            };
            let mut companions = vec![Of(of)];
            let mut names = vec![(0, Name::Is(system))];
            match operation {
                Operation::Product { sum } | Operation::PowerOfTwo { sum } => {
                    companions.push(Of(sum));
                    names.push((
                        1,
                        Name::Naming(
                            |known| match known {
                                Known::Operation {
                                    operation: Operation::Sum,
                                    of,
                                } => Some(of),
                                _ => None,
                            },
                            0,
                        ),
                    ));
                }
                Operation::SignedDifference { integer } => {
                    companions.push(Of(integer));
                    names.push((
                        1,
                        Name::Naming(
                            |known| match known {
                                Known::Integer { natural } => Some(natural),
                                _ => None,
                            },
                            0,
                        ),
                    ));
                }
                Operation::LessOrEqual { unit, empty } => {
                    companions.extend([Of(unit), Of(empty)]);
                    names.extend([
                        (1, Name::Is(|known| known == Known::Unit)),
                        (2, Name::Is(|known| known == Known::Empty)),
                    ]);
                }
                _ => {}
            }
            row_of(companions, names, declared(Definition, Any))
        }
        Known::NumberOf { number, of } => match number {
            NumberOf::Bits => row_of(
                vec![Of(of)],
                vec![(0, Name::Is(is_natural))],
                external(function(vec![Any, stated_any(is_float)], named(0, vec![]))),
            ),
            NumberOf::Natural { fixed } | NumberOf::Integer { fixed } => {
                let signed = matches!(number, NumberOf::Integer { .. });
                let companions = vec![
                    Of(of),
                    Of(fixed),
                    Companion::Through(1, |known| match known {
                        Known::FixedInteger { sign, .. } => Some(sign),
                        _ => None,
                    }),
                    Companion::Through(1, |known| match known {
                        Known::FixedInteger { width, .. } => Some(width),
                        _ => None,
                    }),
                ];
                // `function (width: Width, x: FixedInteger(.Unsigned,
                // width)) -> Natural`, or `function (sign: Sign, width:
                // Width, x: FixedInteger(sign, width)) -> Integer`: the
                // row of two such integers calls it at the arguments of
                // their type.
                let (system, type_): (fn(Known) -> bool, _) = match signed {
                    true => (
                        |known| matches!(known, Known::Integer { .. }),
                        function(
                            vec![
                                named(2, vec![]),
                                named(3, vec![]),
                                named(1, vec![Binder(0), Binder(1)]),
                            ],
                            named(0, vec![]),
                        ),
                    ),
                    false => (
                        is_natural,
                        function(
                            vec![
                                named(3, vec![]),
                                named(1, vec![Pattern::Constructor(2, 0), Binder(0)]),
                            ],
                            named(0, vec![]),
                        ),
                    ),
                };
                row_of(
                    companions,
                    vec![
                        (0, Name::Is(system)),
                        (
                            1,
                            Name::Is(|known| matches!(known, Known::FixedInteger { .. })),
                        ),
                    ],
                    external(type_),
                )
            }
        },
        Known::View => alone(former(
            Any,
            2,
            vec![Pattern::Function {
                // The number of a value, `function (x: T) -> N`, first.
                binders: vec![Any, Any, function(vec![Binder(0)], Binder(1))],
                more: true,
                runs: false,
                result: Box::new(Any),
            }],
        )),
        Known::ViewOf { view, former } => row_of(
            vec![Of(view), Of(former)],
            vec![(0, Name::Is(|known| known == Known::View))],
            declared(
                Declared::Any,
                Pattern::Over {
                    companion: 1,
                    result: Box::new(named(0, vec![Pattern::Named(1, Given::Bound), Any])),
                },
            ),
        ),
        Known::Instance { .. } => alone(declared(Declared::Any, Any)),
    })
}

/// `Layout`, a `type` of no binder whose constructors hold, in order,
/// what `language/memory.md`, Layout, says.
fn layout() -> Shape {
    let itself = || own(vec![]);
    let number = || stated(is_natural, vec![]);
    // A number by a flag of two constructors of no field, a byte, an
    // address and code.
    let scalar = former(
        Any,
        0,
        vec![
            function(vec![shaped(enumeration(2))], own(vec![])),
            own(vec![]),
            own(vec![]),
            own(vec![]),
        ],
    );
    let node = |fields: Vec<Pattern>| function(fields, itself());
    former(
        Any,
        0,
        vec![
            // `.Scalar(kind, size, align)`.
            node(vec![shaped(scalar), number(), number()]),
            // `.Array(element, count)`.
            node(vec![itself(), number()]),
            // `.Unaligned(inner)`.
            node(vec![itself()]),
            // `.Record(fields, size, align)`.
            node(vec![itself(), number(), number()]),
            // `.Field(offset, layout, rest)`.
            node(vec![number(), itself(), itself()]),
            // `.Erased(rest)`.
            node(vec![itself()]),
            // `.End`.
            itself(),
            // `.Tagged(constructors, tag, start, size, align)`.
            node(vec![itself(), number(), number(), number(), number()]),
            // `.Untagged(constructors, size, align)`.
            node(vec![itself(), number(), number()]),
            // `.Choice(record, rest)`.
            node(vec![itself(), itself()]),
            // `.Last(record)`.
            node(vec![itself()]),
            // `.Niche(constructors, held, at, width, low, size, align)`.
            node(vec![
                itself(),
                number(),
                number(),
                number(),
                number(),
                number(),
                number(),
            ]),
        ],
    )
}

/// What `applied` asks of the member a value applies: that it is this
/// one, that it is stated a name that holds, or that it has a shape.
#[derive(Clone, Copy)]
enum Is<'a> {
    Member(Global),
    Stated(fn(Known) -> bool),
    Shaped(&'a Shape),
}

/// Whether `member` has `shape`; `companions` are those of the row,
/// resolved, which its patterns name.
#[waits]
fn has_shape<'w, 'b, 'a>(
    reader: Reader<'w, 'b>,
    companions: Values<Global>,
    member: Global,
    shape: &'a Shape,
) -> Result<bool, Wrong> {
    let Some(declaration) = reader.declaration(member) else {
        return Ok(false);
    };
    let kind = match declaration {
        Declaration::External { .. } => Declared::External,
        Declaration::Definition { .. } => Declared::Definition,
        Declaration::Former { parameters, .. } => Declared::Former(parameters),
        Declaration::Declared { .. } | Declaration::Constructor { .. } => Declared::Any,
    };
    if shape.declared != Declared::Any && shape.declared != kind {
        return Ok(false);
    }
    let type_ = reader.declared_type(member, Instance::OWN).await?;
    if !matches(reader, companions, member, type_, &shape.type_).await? {
        return Ok(false);
    }
    if let Some(patterns) = &shape.constructors {
        let constructors = reader
            .world
            .source(member.source)
            .constructors(member.member);
        if constructors.len() != patterns.len() {
            return Ok(false);
        }
        for at in 0..constructors.len() {
            let constructor = Global {
                source: member.source,
                member: constructors[at],
            };
            let type_ = reader.declared_type(constructor, Instance::OWN).await?;
            if !matches(reader, companions, member, type_, &patterns[at]).await? {
                return Ok(false);
            }
        }
    }
    if let Some(pattern) = &shape.body {
        let Declaration::Definition { body, .. } = declaration else {
            return Ok(false);
        };
        let function = reader
            .evaluate(member.source, Instance::OWN, Environment::EMPTY, body)
            .await?;
        let mut inside = reader;
        let mut variables = Values::new(run);
        if let Node::FunctionType { closure, .. } =
            reader.store().node(reader.weak_head(type_).await?)
        {
            let (under, bound) = reader
                .under_binders(closure)
                .await
                .map(|(under, bound)| (under, Values::of(run, &bound)))?;
            inside = under;
            variables = bound;
        }
        let at = inside
            .apply_values(function, Values::of(run, variables.read(&run)))
            .await?;
        if !matches(inside, companions, member, at, pattern).await? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `value`, read by `reader`, is of `pattern`; `itself` is the
/// member whose shape is read.
#[waits]
fn matches<'w, 'b, 'a>(
    reader: Reader<'w, 'b>,
    companions: Values<Global>,
    itself: Global,
    value: Value,
    pattern: &'a Pattern,
) -> Result<bool, Wrong> {
    let store = reader.store();
    let value = reader.weak_head(value).await?;
    Ok(match pattern {
        Pattern::Any => true,
        Pattern::Sort(sorted) => match store.node(value) {
            Node::Sort { class, .. } => match sorted {
                Sorted::Any => true,
                Sorted::Bare => class.is_none(),
                Sorted::Of(of) => class == Some(*of),
            },
            _ => false,
        },
        Pattern::Binder(level) => value == store.variable(*level),
        Pattern::Own(given) => {
            applied(
                reader,
                companions,
                (itself, value),
                given,
                Is::Member(itself),
            )
            .await?
        }
        Pattern::Named(companion, given) => {
            let named = companions.get(run, usize::from(*companion));
            applied(
                reader,
                companions,
                (itself, value),
                given,
                Is::Member(named),
            )
            .await?
        }
        Pattern::Stated(is, given) => {
            applied(reader, companions, (itself, value), given, Is::Stated(*is)).await?
        }
        Pattern::Shaped(shape, given) => {
            applied(
                reader,
                companions,
                (itself, value),
                given,
                Is::Shaped(shape),
            )
            .await?
        }
        Pattern::Constructor(companion, number) => {
            let former = companions.get(run, usize::from(*companion));
            let constructors = reader
                .world
                .source(former.source)
                .constructors(former.member);
            match (reader.applied(value), constructors.get(*number)) {
                (Some((global, _, arguments)), Some(member)) => {
                    arguments.is_empty()
                        && global
                            == Global {
                                source: former.source,
                                member: *member,
                            }
                }
                _ => false,
            }
        }
        Pattern::Function {
            binders,
            more,
            runs,
            result,
        } => {
            let Node::FunctionType { kind, closure } = store.node(value) else {
                return Ok(false);
            };
            let count = reader.binders(closure);
            if (*runs && kind != Kind::Runs)
                || count < binders.len()
                || (!more && count != binders.len())
            {
                return Ok(false);
            }
            let mut inside = reader;
            let variables = Values::new(run);
            for index in 0..count {
                let type_ = inside
                    .binder_type_values(closure, Values::of(run, variables.read(&run)))
                    .await?;
                if let Some(binder) = binders.get(index)
                    && !matches(inside, companions, itself, type_, binder).await?
                {
                    return Ok(false);
                }
                let (under, variable) = inside.bound(type_);
                inside = under;
                variables.push(run, variable);
            }
            let returned = inside
                .result_values(closure, Values::of(run, variables.read(&run)))
                .await?;
            matches(inside, companions, itself, returned, result).await?
        }
        Pattern::OneBinder { count, of, result } => {
            let Node::FunctionType { closure, .. } = store.node(value) else {
                return Ok(false);
            };
            if reader.binders(closure) != *count {
                return Ok(false);
            }
            let mut inside = reader;
            let variables = Values::new(run);
            let mut found = 0;
            for _ in 0..*count {
                let type_ = inside
                    .binder_type_values(closure, Values::of(run, variables.read(&run)))
                    .await?;
                if matches(inside, companions, itself, type_, of).await? {
                    found += 1;
                }
                let (under, variable) = inside.bound(type_);
                inside = under;
                variables.push(run, variable);
            }
            let returned = inside
                .result_values(closure, Values::of(run, variables.read(&run)))
                .await?;
            found == 1 && matches(inside, companions, itself, returned, result).await?
        }
        Pattern::Ends(result) => {
            let (inside, at) = reader.ends_in(value).await?;
            matches(inside, companions, itself, at, result).await?
        }
        Pattern::Tuple { last, more } => {
            let Node::TupleType(closure) = store.node(value) else {
                return Ok(false);
            };
            let count = reader.binders(closure);
            if count < last.len() || (!more && count != last.len()) {
                return Ok(false);
            }
            let before = count - last.len();
            let mut inside = reader;
            let variables = Values::new(run);
            for index in 0..count {
                let type_ = inside
                    .binder_type_values(closure, Values::of(run, variables.read(&run)))
                    .await?;
                if index >= before
                    && !matches(inside, companions, itself, type_, &last[index - before]).await?
                {
                    return Ok(false);
                }
                let (under, variable) = inside.bound(type_);
                inside = under;
                variables.push(run, variable);
            }
            true
        }
        Pattern::Applied(level, given) => {
            let arguments = match store.node(value) {
                Node::Waits {
                    head: Head::Variable(head),
                    spine,
                } if head == *level => match store.eliminations(spine)[..] {
                    [Elimination::Apply(arguments)] => Some(arguments),
                    _ => None,
                },
                _ => None,
            };
            match arguments {
                Some(arguments) => {
                    let arguments = Values::of(run, store.list(arguments));
                    all(reader, companions, itself, arguments, given).await?
                }
                None => false,
            }
        }
        Pattern::BinderOf {
            companion,
            index,
            given,
        } => {
            let of = companions.get(run, usize::from(*companion));
            let declared = reader.declared_type(of, Instance::OWN).await?;
            let Node::FunctionType { closure, .. } = store.node(reader.weak_head(declared).await?)
            else {
                return Ok(false);
            };
            if reader.binders(closure) <= *index || given.len() != *index {
                return Ok(false);
            }
            let before = Values::new(run);
            for level in given {
                before.push(run, store.variable(*level));
            }
            let asked = reader.binder_type_values(closure, before).await?;
            same(reader, value, asked).await?
        }
        Pattern::Over { companion, result } => {
            let of = companions.get(run, usize::from(*companion));
            let declared = reader.declared_type(of, Instance::OWN).await?;
            // A former of no binder is given no argument.
            let theirs = match store.node(reader.weak_head(declared).await?) {
                Node::FunctionType { closure, .. } if reader.binders(closure) > 0 => Some(closure),
                _ => None,
            };
            let Some(theirs) = theirs else {
                return matches(reader, companions, itself, value, result).await;
            };
            let Node::FunctionType { closure: ours, .. } = store.node(value) else {
                return Ok(false);
            };
            let count = reader.binders(theirs);
            if reader.binders(ours) != count {
                return Ok(false);
            }
            let mut inside = reader;
            let variables = Values::new(run);
            for _ in 0..count {
                let type_ = inside
                    .binder_type_values(ours, Values::of(run, variables.read(&run)))
                    .await?;
                let asked = inside
                    .binder_type_values(theirs, Values::of(run, variables.read(&run)))
                    .await?;
                if !same(inside, type_, asked).await? {
                    return Ok(false);
                }
                let (under, variable) = inside.bound(type_);
                inside = under;
                variables.push(run, variable);
            }
            let returned = inside
                .result_values(ours, Values::of(run, variables.read(&run)))
                .await?;
            matches(inside, companions, itself, returned, result).await?
        }
    })
}

/// Whether `value` is a member that `is` holds of, applied to what
/// `given` asks; `itself` is the member whose shape is read.
#[waits]
fn applied<'w, 'b, 'a>(
    reader: Reader<'w, 'b>,
    companions: Values<Global>,
    (itself, value): (Global, Value),
    given: &'a Given,
    is: Is<'a>,
) -> Result<bool, Wrong> {
    let Some((global, arguments)) = reader
        .applied(value)
        .map(|(global, _, arguments)| (global, Values::of(run, &arguments)))
    else {
        return Ok(false);
    };
    let holds = match is {
        Is::Member(member) => global == member,
        Is::Stated(is) => reader.known(global).is_some_and(is),
        Is::Shaped(shape) => {
            // A shape is read in no context: its binders are its own.
            let fresh = Reader {
                context: Context::EMPTY,
                depth: 0,
                ..reader
            };
            has_shape(fresh, companions, global, shape).await?
        }
    };
    if !holds {
        return Ok(false);
    }
    match given {
        Given::Any => Ok(true),
        Given::Exactly(patterns) => all(reader, companions, itself, arguments, patterns).await,
        Given::Bound => {
            if arguments.len(run) != reader.depth as usize {
                return Ok(false);
            }
            for level in 0..arguments.len(run) {
                if reader.weak_head(arguments.get(run, level)).await?
                    != reader.store().variable(level as u32)
                {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

/// Whether each of `values` is of the pattern at its place.
#[waits]
fn all<'w, 'b, 'a>(
    reader: Reader<'w, 'b>,
    companions: Values<Global>,
    itself: Global,
    values: Values<Value>,
    patterns: &'a [Pattern],
) -> Result<bool, Wrong> {
    if values.len(run) != patterns.len() {
        return Ok(false);
    }
    for at in 0..values.len(run) {
        if !matches(
            reader,
            companions,
            itself,
            values.get(run, at),
            &patterns[at],
        )
        .await?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether two types are one, their levels aside.
#[waits]
fn same<'w, 'b>(reader: Reader<'w, 'b>, left: Value, right: Value) -> Result<bool, Wrong> {
    reader
        .compare(reader.depth, left, right, Comparison::Same)
        .await
}

#[cfg(test)]
mod tests {
    use luminus_terms::{
        Binder, Block, Default, Kind, Known, KnownKind, Target, Term, TermBuilder,
    };

    use crate::known_blocks::{equal, proposition};
    use crate::world::Wrong;
    use crate::{Verdict, admit};

    fn binder(type_: Term) -> Binder {
        Binder {
            type_,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        }
    }

    fn refused_as(block: &Block, kind: KnownKind) -> bool {
        matches!(
            admit(block),
            Verdict::Refused(fault) if fault.wrong == Wrong::KnownShape(kind)
        )
    }

    /// `type { Zero, Successor(predecessor: Self, ...) }`, of `fields`
    /// fields of the type itself, stated the `Natural`.
    fn natural(fields: usize) -> Block {
        let mut builder = TermBuilder::new();
        let (natural, zero, successor) = (builder.reserve(), builder.reserve(), builder.reserve());
        let site = builder.site();
        let sort = builder.sort(None, Some(site));
        builder.former(natural, sort, 0, None);
        let itself = builder.mention(Target::Own(natural), None);
        builder.constructor(zero, natural, itself);
        let binders: Vec<_> = (0..fields)
            .map(|_| (builder.bind(), binder(itself)))
            .collect();
        let type_ = builder.function_type(Kind::Erased, &binders, itself);
        builder.constructor(successor, natural, type_);
        builder.state_known(natural, Some(Known::Natural));
        builder.freeze().unwrap()
    }

    #[test]
    fn a_natural_of_its_shape_stands_and_one_of_another_is_refused() {
        assert_eq!(admit(&natural(1)), Verdict::Admitted);
        assert!(refused_as(&natural(2), KnownKind::Natural));
    }

    #[test]
    fn a_unit_and_an_empty_are_read_by_their_constructors() {
        assert_eq!(admit(&proposition(1, Known::Unit).0), Verdict::Admitted);
        assert_eq!(admit(&proposition(0, Known::Empty).0), Verdict::Admitted);
        assert!(refused_as(
            &proposition(1, Known::Empty).0,
            KnownKind::Empty
        ));
        assert!(refused_as(&proposition(2, Known::Unit).0, KnownKind::Unit));
    }

    #[test]
    fn an_equal_names_a_unit_and_an_empty() {
        let unit = proposition(1, Known::Unit);
        let empty = proposition(0, Known::Empty);
        assert_eq!(admit(&equal(&unit, &empty).0), Verdict::Admitted);
        assert!(refused_as(&equal(&empty, &unit).0, KnownKind::Equal));
    }

    /// `function (P: Type) -> Type`, defined as the function of `P` to
    /// itself where `itself`, and to `()` otherwise, stated `Gives`.
    fn gives(itself: bool) -> Block {
        let mut builder = TermBuilder::new();
        let gives = builder.reserve();
        let site = builder.site();
        let (types, returned) = (
            builder.sort(None, Some(site)),
            builder.sort(None, Some(site)),
        );
        let of = builder.bind();
        let type_ = builder.function_type(Kind::Erased, &[(of, binder(types))], returned);
        let types = builder.sort(None, Some(site));
        let of = builder.bind();
        let body = match itself {
            true => builder.variable(of),
            false => builder.tuple_type(&[]),
        };
        let function = builder.function(Kind::Erased, &[(of, binder(types))], body);
        builder.define(gives, type_, function);
        builder.close_cycle(&[(gives, &[], Box::default())]);
        builder.state_known(gives, Some(Known::Gives));
        builder.freeze().unwrap()
    }

    #[test]
    fn a_gives_is_read_by_its_body() {
        assert_eq!(admit(&gives(true)), Verdict::Admitted);
        assert!(refused_as(&gives(false), KnownKind::Gives));
    }
}
