//! A frozen block written again into a builder, with one change.
//!
//! The copy reads the block through `Read` and writes each member, each
//! term and each thing the block states with the builder, in the order
//! of the clock of the block, so that each is written at the position it
//! was: a declaration, a body and a cycle closed each advance the clock
//! once. Its terms are walked in one order, and each occurrence of a
//! term has its number in it: a change names the occurrence it is made
//! at, since a term of a block is shared and only one of its occurrences
//! is changed. A site is mapped to a new one once, and a path is written
//! again from its parent and the site it reads. What the block states of
//! its levels is not copied: the kernel derives it.
//!
//! Every form, every declaration and every statement is matched with no
//! rest, so a form or a stated thing added to the terms does not compile
//! here until the copy writes it.
//!
//! Time: O(the occurrences of the terms of the block). Space: the block
//! written again, and a word for each site.

use std::sync::Arc;

use luminus_structures::{Integer, Map};
use luminus_terms::arithmetic::Step;
use luminus_terms::{
    Binder, Block, Bound, Branch, Class, Declaration, Default, Form, Kind, Kinded, Known, Measure,
    Member, Name, Never, OfSite, Primitive, Read, SequenceStatement, Site, Stated, Target, Term,
    TermBuilder, Variable,
};

/// A member of another block an edit writes a mention of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Other {
    /// `Poison`, a `free Type` nothing else is.
    PoisonType,
    /// `Once`, a `linear Type`.
    Once,
    /// `Grow`, a declared former of one type.
    Grow,
    /// `OfItsThread`, a `tracked Type` with no instance: of one thread,
    /// since no `NoMask` holds of it.
    OfItsThread,
    /// `Unshared`, a `ghost Type` with no instance: no lambda captures a
    /// value of it, since no `Capturable` holds of it.
    Unshared,
    /// `step`, an external function of no binder that runs and gives a
    /// `Poison`.
    Step,
    /// `arbitrary`, an erased external from a type to a value of it.
    Arbitrary,
}

/// A change at one occurrence of a term.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Edit {
    /// The term is `poison`, of a type nothing else has.
    Poison,
    /// The term is a mention of a member of the block of `poison`.
    Other(Other),
    /// The term is a mention of a member of the block.
    Own(Member),
    /// A function or a function type of another kind.
    Kind(Kind),
    /// A binder of a function or a function type with another mark.
    Mark { binder: usize, mark: Option<Class> },
    /// A binder of a function that is a key where it is none, and none
    /// where it is one.
    Key { binder: usize },
    /// A binder of a function type given the default the checker finds.
    Default { binder: usize },
    /// A binder of a function or a function type of type `Poison`.
    BinderType { binder: usize },
    /// The term is `Grow` of it.
    Grown,
    /// A function with one binder more than it has, of type `Poison`.
    ExtraBinder,
    /// A function type gives `Unit`, and a function gives its value.
    GivesUnit,
    /// A function type, and a function, with one binder more, held
    /// `ghost`, of type `Unshared`; the first lambda that runs in the
    /// body of the function reads it first.
    Captures,
    /// The branch of a `match` for one constructor given to another.
    BranchNumber { from: u32, to: u32 },
    /// The branch of a `match` for a constructor binds one name more
    /// than the constructor has fields.
    ExtraField { number: u32 },
    /// The type a branch states for its first hypothesis is `unit`.
    Hypothesis { number: u32 },
    /// A `match` without the branch of a constructor.
    DropBranch { number: u32 },
    /// A `match` without its proof that related values give one value.
    DropRespects,
    /// Two arguments of a call trade places.
    Swap { left: usize, right: usize },
    /// An argument of a call is a second copy of another.
    Double { from: usize, to: usize },
    /// A call without one of its arguments.
    DropArgument(usize),
    /// A call is one of its arguments alone.
    Collapse(usize),
    /// The last argument of a call is `arbitrary` of its first.
    Unheld,
    /// The last argument of a call, a piece of a fuel, is the maker of
    /// the fuel at the measure the piece is below (`measure`), as the
    /// entry of the callee passes it: a fresh fuel.
    FreshFuel {
        maker: Target,
        site: bool,
        measure: Term,
    },
    /// A move of a view made the other way.
    OtherWay,
    /// A mention, in a field of a constructor, of the former of the
    /// constructor, written as a function from it to it.
    Negative,
    /// The term is the body of a function from `Poison`.
    Lambda,
    /// The term is called with no argument.
    Applied,
    /// The term is the first field of a tuple of it alone.
    Tupled,
    /// A statement that takes a value apart takes it as another
    /// constructor.
    TakeConstructor { statement: usize, to: u32 },
    /// A statement that opens a record takes it apart as the first
    /// constructor of a `type`.
    OpenToTake { statement: usize },
    /// A statement that binds a name states the type `Poison` for it.
    BindType { statement: usize },
    /// A statement that takes a value apart states the type `Poison` for
    /// its sequence.
    TakeType { statement: usize },
    /// A statement that binds a join point states it goes down by no
    /// list.
    JoinOrder { statement: usize },
    /// A statement that binds a join point whose turns wait states they
    /// wait on the binder after the one they do.
    JoinWaits { statement: usize },
    /// A statement `_: Poison = step()` stands just before the statement
    /// of that place.
    StepBefore { statement: usize },
    /// A list with no item.
    NoItems,
    /// A binder of the function of a join point, and of its type, made
    /// a key.
    JoinKey { statement: usize, binder: usize },
    /// An argument of the type of a binder of the function of a join
    /// point, and of its type, a call of `former` there, is `.Successor`
    /// of what it was: the second constructor of the `Natural` the former
    /// declares that binder of.
    JoinSuccessor {
        statement: usize,
        binder: usize,
        argument: usize,
        former: Target,
    },
    /// The same, at a binder of a function or a function type.
    Successor {
        binder: usize,
        argument: usize,
        former: Target,
    },
    /// A number or a list stated at the type `Poison`.
    NumberType,
    /// A number of 97 bits.
    Huge,
    /// A variable bound by a statement to a value is that value.
    Inline,
    /// A variable is the variable of another binder, by its index here.
    Variable(u32),
    /// A sort of another class.
    SortClass(Option<Class>),
    /// The value of a definition, or the body of the function that is its
    /// value, is the sort its type gives, at the same site.
    OwnSort { class: Option<Class>, site: Site },
    /// A decided hole whose certificate lacks its last step.
    ShorterCertificate,
    /// A decided hole without its last hypothesis, the last binder of its
    /// goal.
    FewerFacts,
    /// A decided hole with a binder more after the last of its goal, a
    /// hypothesis no reading reads.
    SurplusHypothesis,
    /// A certificate with a step before its last that adds the fact the
    /// last step ends at, which no step reads.
    SurplusStep,
    /// A `match` that holds no proof that related values give one value
    /// holds one, `poison` under its three names.
    SurplusRespects,
}

/// The one change of a copy.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Change {
    /// None: the copy is the block.
    Nothing,
    /// An edit at the occurrence of that number.
    Term { at: usize, edit: Edit },
    /// Every list, in the terms of a member, of the binders at these
    /// places of the scope, in this order, is the list of no item. The
    /// places of the binders of a member are the same in its type and in
    /// its body, so the list is one wherever it is written.
    NoItemsOf { member: Member, binders: Vec<usize> },
    /// A definition stated to be an action or not.
    Acts(Member, luminus_terms::Acts),
    /// A definition stated to end by another list.
    Order(Member, Box<[Measure]>),
    /// A definition stated not to hold what may not end at one of the
    /// places its block states, counted from the first.
    Ends(Member, usize),
    /// A member stated to give a proof.
    GivesProof(Member),
    /// A member stated to be another name the rules know.
    Known(Member, Option<Known>),
    /// The block states it reads a rule of computation of one of its own
    /// members.
    OwnRule(Member),
    /// None to the block: the scope it is shown in answers no member for
    /// the row of the member it states it read in a role at that place
    /// among those (`shown`).
    Unanswered(usize),
    /// A former states another number of parameters.
    Parameters(Member, u32),
    /// A declared member states a binder `strict`.
    Polarity(Member, u32),
    /// Every name of a binder is another: nothing reads one, so the
    /// block stands as it did.
    Names,
    /// A binder of a definition held with another mark, in its type and
    /// in its body alike.
    MarkMember {
        member: Member,
        binder: usize,
        mark: Option<Class>,
    },
    /// A definition of another kind, in its type and in its body alike.
    KindMember { member: Member, kind: Kind },
    /// A binder of a definition of type `Poison`, in its type and in its
    /// body alike.
    BinderTypeMember { member: Member, binder: usize },
    /// A definition gives the value of `Unit`, in its type and in its
    /// body alike.
    GivesUnitMember(Member),
    /// A definition takes one binder more, of type `Unshared`, which the
    /// first lambda that runs in its body reads.
    CapturesMember(Member),
}

/// Members of other blocks the edits write.
#[derive(Clone)]
pub struct Others {
    pub poison: (Arc<Block>, Member),
    pub poison_type: (Arc<Block>, Member),
    pub once: (Arc<Block>, Member),
    pub grow: (Arc<Block>, Member),
    pub of_its_thread: (Arc<Block>, Member),
    pub unshared: (Arc<Block>, Member),
    pub step: (Arc<Block>, Member),
    pub arbitrary: (Arc<Block>, Member),
    pub unit: Option<(Arc<Block>, Member)>,
    /// The one value of `Unit`, its constructor.
    pub unit_value: Option<(Arc<Block>, Member)>,
}

/// What the copy knows of a binder open in the block.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    variable: Variable,
    /// Its type and its mark, where its type is closed.
    pub held: Option<(Term, Option<Class>)>,
    /// Its type as its binder writes it and its mark, closed or not, for
    /// a binder of a function.
    pub declared: Option<(Term, Option<Class>)>,
    /// The value a statement binds it to, and how many binders stand
    /// around the value.
    pub value: Option<(Term, usize)>,
    /// The member whose body binds it as its binder of that position.
    pub origin: Option<(Member, usize)>,
    /// How many bodies of functions stand around it.
    pub lambdas: usize,
}

impl Entry {
    /// Whether two entries are of one binder.
    pub fn same_binder(&self, other: &Entry) -> bool {
        self.variable == other.variable
    }
}

/// A variable the walk sees.
#[derive(Clone, Debug)]
pub struct VariableSeen {
    pub entry: Entry,
    /// The other binders, the nearest first, each with its index here.
    pub near: Vec<(u32, Entry)>,
}

/// How many binders around a variable are shown with it.
const NEAR: usize = 16;

/// What the walk sees at an occurrence, for whoever chooses where to
/// change a block.
pub struct Seen<'b> {
    pub at: usize,
    /// The term of the block at the occurrence, and the occurrence it is
    /// a term of; none at a root.
    pub term: Term,
    pub parent: Option<usize>,
    pub form: Form<'b, Never>,
    /// The member whose terms hold it; none for a rule the block states.
    pub member: Option<Member>,
    /// Whether the occurrence stands in a type: the type of a member or
    /// of a binder, a result type, a motive, a hypothesis.
    pub in_type: bool,
    /// The former of the constructor in whose type it stands, where it
    /// stands in the type of a field.
    pub in_field: Option<Member>,
    /// Where it is the whole type of a binder: the place of the binder
    /// among those of its form, and its mark.
    pub binder: Option<(usize, Option<Class>)>,
    /// Whether it is the whole declared type of its member.
    pub root: bool,
    /// The former of the constructor in whose type it stands.
    pub in_constructor: Option<Member>,
    /// Whether it stands in an argument of a declared former that states
    /// the binder `unused`: no value holds it, so positivity reads nothing
    /// there (`language/syntax.md`, Inductive types, Positivity).
    pub in_unused: bool,
    /// Where it is an argument of a call: the callee and its position.
    pub argument_of: Option<(Term, usize)>,
    /// For a `match` on a variable, what is known of its binder.
    pub scrutinee: Option<Entry>,
    /// The scrutinee of each `match` and each statement that takes a
    /// value apart around it whose branch it stands in, the outermost
    /// first: what a variable may be refined by there. None for one that
    /// is no variable.
    pub refining: Vec<Option<Entry>>,
    /// Whether it stands in the body of a function that runs, and in no
    /// type.
    pub runs: bool,
    /// How many bodies of functions stand around it.
    pub lambdas: usize,
    /// Whether it is the function of a join point.
    pub join: bool,
    /// Whether it stands in the body of a join point.
    pub in_join: bool,
    /// The places in the scope of the binders a list of variables reads,
    /// in its order.
    pub lists: Option<Vec<usize>>,
    /// For a call, each argument that is a variable: the type and the
    /// mark of its binder, where the binder states a type that sees no
    /// other binder.
    pub held: Vec<Option<(Term, Option<Class>)>>,
    /// For a variable, what is known of its binder and those near.
    pub variable: Option<VariableSeen>,
    /// The form it is a term of, by `shape`, and which of the terms of
    /// that form it is, in the order of the walk; none at a root.
    pub within: Option<(&'static str, usize)>,
}

impl Seen<'_> {
    /// Whether the occurrence is a `match` that holds the proof that
    /// related values give one value.
    pub fn form_respects(&self) -> bool {
        matches!(
            self.form,
            Form::Match {
                respects: Some(_),
                ..
            }
        )
    }
}

/// A copy in work.
pub struct Copy<'b> {
    from: &'b Block,
    pub builder: TermBuilder<'b>,
    change: Change,
    others: &'b Others,
    sites: Map<Site, Site>,
    names: Map<Name, Name>,
    /// Each binder open in the block, the innermost last.
    scope: Vec<Entry>,
    /// The kind of each function whose body is walked, the innermost
    /// last.
    kinds: Vec<Kind>,
    /// How many of `kinds` are the functions of join points, which are
    /// code of the function around them and close over nothing.
    join_bodies: usize,
    /// Whether the next function copied is that of a join point.
    join_next: bool,
    /// The type written for each member declared ahead, which its
    /// declaration writes again.
    ahead: Map<Member, Term>,
    /// The number of the next occurrence.
    next: usize,
    member: Option<Member>,
    in_type: u32,
    in_constructor: Option<Member>,
    /// How many binder types it stands in.
    in_binder: u32,
    /// How many arguments of a declared former stated `unused` it stands
    /// in.
    in_unused: u32,
    /// How many arguments of a call where nothing runs stand around the
    /// term: of an erased callee.
    in_erased_call: u32,
    /// The scrutinee of each branch around the term (`Seen::refining`).
    refining: Vec<Option<Entry>>,
    /// Where the next occurrence is the whole type of a binder, its place
    /// and its mark.
    binder_next: Option<(usize, Option<Class>)>,
    /// Whether the next occurrence is the whole declared type.
    root_next: bool,
    /// Where the next occurrence is an argument of a call.
    argument_next: Option<(Term, usize)>,
    /// An edit for the next occurrence, where the change is to a member.
    forced: Option<Edit>,
    /// The binders of the body of a member, where the next function is
    /// that body.
    body_of: Option<Member>,
    /// The form whose terms are walked, and how many of them were.
    within: Option<(&'static str, usize)>,
    /// Whoever looks at each occurrence.
    seen: Option<&'b mut dyn FnMut(Seen<'b>)>,
    /// The binder of type `Unshared` the next lambda that runs reads
    /// first (`Edit::Captures`).
    captured: Option<Variable>,
    /// The occurrences being written, the innermost last.
    open: Vec<usize>,
    /// For each occurrence a try is at, the changes written in its place
    /// beside the block, each with its index among the tries.
    tries: Map<usize, Vec<(usize, Change)>>,
    /// The term written at each occurrence a try is at, and the term
    /// written for each try.
    tried: Vec<Option<(Term, Term)>>,
}

/// Copies a block with one change. Freezing what it gives may fail, where
/// the change leaves a term that no builder can freeze.
pub fn copy<'b>(from: &'b Block, change: Change, others: &'b Others) -> TermBuilder<'b> {
    let mut copy = Copy::new(from, change, others, None);
    copy.members();
    copy.builder
}

/// Copies a block with no change, and beside it, for each try, the term
/// at its occurrence written again with its change: the builder, and for
/// each try the term written at the occurrence and the term written for
/// the try, both in the builder, in the order of the tries.
pub fn copy_trying<'b>(
    from: &'b Block,
    others: &'b Others,
    tries: &[(usize, Change)],
) -> (TermBuilder<'b>, Vec<(Term, Term)>) {
    let mut copy = Copy::new(from, Change::Nothing, others, None);
    for (index, (at, change)) in tries.iter().enumerate() {
        copy.tries
            .entry(*at)
            .or_default()
            .push((index, change.clone()));
    }
    copy.tried = vec![None; tries.len()];
    copy.members();
    let tried = copy
        .tried
        .into_iter()
        .map(|tried| tried.expect("the copy writes every occurrence"))
        .collect();
    (copy.builder, tried)
}

/// Walks a block as `copy` does, and shows each occurrence.
pub fn walk<'b>(from: &'b Block, others: &'b Others, seen: &'b mut dyn FnMut(Seen<'b>)) {
    let mut copy = Copy::new(from, Change::Nothing, others, Some(seen));
    copy.members();
}

/// The block and the member a target names, seen from a block.
pub fn resolve(block: &Block, target: Target) -> Option<(&Block, Member)> {
    match target {
        Target::Own(member) => Some((block, member)),
        Target::Imported(import) => {
            let (other, member) = block.imported(import);
            Some((other.as_ref(), member))
        }
    }
}

impl<'b> Copy<'b> {
    fn new(
        from: &'b Block,
        change: Change,
        others: &'b Others,
        seen: Option<&'b mut dyn FnMut(Seen<'b>)>,
    ) -> Self {
        Self {
            from,
            builder: TermBuilder::new(),
            change,
            others,
            sites: Map::default(),
            names: Map::default(),
            scope: Vec::new(),
            kinds: Vec::new(),
            join_bodies: 0,
            join_next: false,
            captured: None,
            ahead: Map::default(),
            next: 0,
            member: None,
            in_type: 0,
            in_constructor: None,
            in_binder: 0,
            in_unused: 0,
            in_erased_call: 0,
            refining: Vec::new(),
            binder_next: None,
            root_next: false,
            argument_next: None,
            forced: None,
            body_of: None,
            within: None,
            seen,
            open: Vec::new(),
            tries: Map::default(),
            tried: Vec::new(),
        }
    }

    /// Writes every member, in the order of the clock.
    fn members(&mut self) {
        let from = self.from;
        let members: Vec<Member> = from.members().collect();
        for _ in &members {
            self.builder.reserve();
        }
        // What each member states, with the members it names as the copy
        // names them.
        let mut stated: Map<Member, Stated> = Map::default();
        for &member in &members {
            let renamed = from
                .stated(member)
                .expect("a member of a block is stated")
                .renamed(&mut |target| self.target(target));
            stated.insert(member, renamed);
        }
        // Each event at its position: a declaration, a body, a cycle.
        let mut events: Vec<(u32, Event)> = Vec::new();
        let mut cycles: Map<u32, Vec<Member>> = Map::default();
        for &member in &members {
            let written = from
                .written(member)
                .expect("a member of a block is written");
            if written.declared < written.defined {
                events.push((written.declared, Event::Ahead(member)));
            }
            events.push((written.defined, Event::Declare(member)));
            if let Some(termination) = from.termination(member) {
                cycles.entry(termination.closed).or_default().push(member);
            }
        }
        for (closed, cycle) in cycles {
            events.push((closed, Event::Close(cycle)));
        }
        events.sort_by_key(|(position, _)| *position);
        for (position, event) in events {
            assert_eq!(
                self.builder.clock() + 1,
                position,
                "the clock of a block advances once at each event"
            );
            match event {
                Event::Ahead(member) => {
                    let type_ = self.root(member, from.declaration(member).unwrap().type_());
                    self.ahead.insert(member, type_);
                    self.builder.declare_ahead(member, type_);
                }
                Event::Declare(member) => self.declare(member),
                Event::Close(cycle) => {
                    let orders: Vec<(Member, Box<[Measure]>)> = cycle
                        .iter()
                        .map(|member| {
                            let order = match &self.change {
                                Change::Order(changed, order) if changed == member => order.clone(),
                                _ => stated[member].termination.as_ref().unwrap().order.clone(),
                            };
                            (*member, order)
                        })
                        .collect();
                    let mut cycle: Vec<luminus_terms::Ending<'_>> =
                        Vec::with_capacity(orders.len());
                    for (member, order) in &orders {
                        let mut holds = stated[member].termination.as_ref().unwrap().holds.to_vec();
                        if let Change::Ends(changed, place) = self.change
                            && changed == *member
                        {
                            holds.remove(place);
                        }
                        cycle.push((*member, &order[..], holds.into_boxed_slice()));
                    }
                    self.builder.close_cycle(&cycle);
                }
            }
        }
        for &member in &members {
            let Stated {
                acts,
                termination: _,
                known,
                gives_proof,
                budget,
                only_when_closed,
                logs,
            } = &stated[&member];
            if let Some(budget) = budget {
                self.builder.state_budget(member, *budget);
            }
            for log in logs.iter() {
                self.builder.state_log(member, *log);
            }
            if *only_when_closed {
                self.builder.state_only_when_closed(member);
            }
            let acts = match self.change {
                Change::Acts(changed, acts) if changed == member => acts,
                _ => *acts,
            };
            if matches!(
                from.declaration(member),
                Some(Declaration::Definition { .. })
            ) {
                self.builder.set_acts(member, acts);
            }
            let gives = *gives_proof || self.change == Change::GivesProof(member);
            self.builder.state_gives_proof(member, gives);
            let known = match &self.change {
                Change::Known(changed, known) if *changed == member => *known,
                _ => *known,
            };
            self.builder.state_known(member, known);
        }
        for rule in from.rules() {
            self.member = None;
            let rule = self.term(*rule);
            self.builder.state_rule(rule);
        }
        if let Change::OwnRule(member) = self.change {
            let rule = self.builder.mention(Target::Own(member), None);
            self.builder.state_rule(rule);
        }
    }

    /// The edit a change to a member makes at the root of its type or of
    /// its body.
    fn member_edit(&self, member: Member) -> Option<Edit> {
        match self.change {
            Change::MarkMember {
                member: changed,
                binder,
                mark,
            } if changed == member => Some(Edit::Mark { binder, mark }),
            Change::KindMember {
                member: changed,
                kind,
            } if changed == member => Some(Edit::Kind(kind)),
            Change::BinderTypeMember {
                member: changed,
                binder,
            } if changed == member => Some(Edit::BinderType { binder }),
            Change::GivesUnitMember(changed) if changed == member => Some(Edit::GivesUnit),
            Change::CapturesMember(changed) if changed == member => Some(Edit::Captures),
            _ => None,
        }
    }

    /// Declares a member as the block declares it.
    fn declare(&mut self, member: Member) {
        let from = self.from;
        match from
            .declaration(member)
            .expect("a member of a block is declared")
        {
            Declaration::Declared { .. } => unreachable!("a frozen block defines every member"),
            Declaration::Definition { type_, body } => {
                let type_ = self.root(member, type_);
                self.member = Some(member);
                self.forced = self.member_edit(member);
                self.body_of = Some(member);
                let body = self.term(body);
                self.body_of = None;
                self.builder.define(member, type_, body);
            }
            Declaration::External {
                type_,
                mark,
                variadic,
                polarities,
                depth,
            } => {
                let type_ = self.root(member, type_);
                let polarities = match self.change {
                    Change::Polarity(changed, position) if changed == member => polarities
                        .with(position, luminus_terms::Polarity::Contained)
                        .expect("the binder is one a polarity can be stated of"),
                    _ => polarities,
                };
                self.builder
                    .external_held(member, type_, mark, variadic, polarities, depth);
            }
            Declaration::Former {
                type_,
                parameters,
                tag,
            } => {
                let type_ = self.root(member, type_);
                let parameters = match self.change {
                    Change::Parameters(changed, parameters) if changed == member => parameters,
                    _ => parameters,
                };
                self.builder.former(member, type_, parameters, tag);
            }
            Declaration::Constructor {
                type_,
                former,
                number: _,
            } => {
                self.in_constructor = Some(former);
                let type_ = self.root(member, type_);
                self.in_constructor = None;
                self.builder.constructor(member, former, type_);
            }
        }
    }

    /// The type of a member, written once where it was declared ahead.
    fn root(&mut self, member: Member, type_: Term) -> Term {
        self.member = Some(member);
        if let Some(written) = self.ahead.get(&member) {
            return *written;
        }
        self.forced = self.member_edit(member);
        self.root_next = true;
        self.typed(|copy| copy.term(type_))
    }

    fn typed<T>(&mut self, write: impl FnOnce(&mut Self) -> T) -> T {
        self.in_type += 1;
        let written = write(self);
        self.in_type -= 1;
        written
    }

    fn name(&mut self, name: Option<Name>) -> Option<Name> {
        let name = name?;
        if let Some(copied) = self.names.get(&name) {
            return Some(*copied);
        }
        let copied = if self.change == Change::Names {
            let text = format!("renamed_{}", self.names.len());
            self.builder.name(&text)
        } else {
            self.builder.name(self.from.text(name))
        };
        self.names.insert(name, copied);
        Some(copied)
    }

    fn site(&mut self, site: Site) -> Site {
        if let Some(copied) = self.sites.get(&site) {
            return *copied;
        }
        let OfSite { path, mentioned } = self.from.of_site(site);
        let copied = match path {
            Some((parent, inner)) => {
                let parent = self.site(parent);
                TermBuilder::path(&mut self.builder, parent, inner)
            }
            None => self.builder.site(),
        };
        if let Some(import) = mentioned
            && let Target::Imported(import) = self.target(Target::Imported(import))
        {
            self.builder.mention_read_at(copied, import);
        }
        self.sites.insert(site, copied);
        copied
    }

    fn target(&mut self, target: Target) -> Target {
        match target {
            Target::Own(member) => Target::Own(member),
            Target::Imported(import) => {
                let (block, member) = self.from.imported(import);
                self.builder.import(block, member)
            }
        }
    }

    fn mention_of(&mut self, (block, member): &'b (Arc<Block>, Member)) -> Term {
        let target = self.builder.import(block, *member);
        let site = block.has_levels().then(|| self.builder.site());
        self.builder.mention(target, site)
    }

    /// A type that calls `former`, written with its argument `argument`
    /// `.Successor` of what it was (`successor`).
    fn successor_at(&mut self, type_: Term, argument: usize, former: Target) -> Term {
        let Form::Application {
            function,
            arguments,
        } = self.from.form(type_)
        else {
            return self.term(type_);
        };
        let function = self.term(function);
        let mut written = Vec::with_capacity(arguments.len());
        for (at, item) in arguments.iter().enumerate() {
            let copied = self.term(item);
            written.push(match at == argument {
                true => self.successor(copied, argument, former),
                false => copied,
            });
        }
        self.builder.application(function, &written)
    }

    /// `.Successor(value)` of the `Natural` that `former` declares its
    /// binder `argument` of; the value as it is where none is found.
    fn successor(&mut self, value: Term, argument: usize, former: Target) -> Term {
        let from = self.from;
        // The block that declares the former, as an `Arc` where it is
        // another, and the former in it.
        let (declaring, of): (Option<&'b Arc<Block>>, Member) = match former {
            Target::Own(member) => (None, member),
            Target::Imported(import) => {
                let (block, member) = from.imported(import);
                (Some(block), member)
            }
        };
        let block: &Block = declaring.map_or(from, |block| block.as_ref());
        let type_ = match block.declaration(of) {
            Some(Declaration::Former { type_, .. } | Declaration::External { type_, .. }) => type_,
            _ => return value,
        };
        let Form::FunctionType { binders, .. } = block.form(type_) else {
            return value;
        };
        if argument >= binders.len() {
            return value;
        }
        let Form::Mention(natural, _) = block.form(binders.get(argument).type_) else {
            return value;
        };
        let (natural_block, natural) = match (natural, declaring) {
            (Target::Imported(import), _) => block.imported(import),
            (Target::Own(member), Some(declaring)) => (declaring, member),
            (Target::Own(_), None) => return value,
        };
        let Some(&successor) = natural_block.constructors(natural).get(1) else {
            return value;
        };
        let target = self.builder.import(natural_block, successor);
        let site = natural_block.has_levels().then(|| self.builder.site());
        let mention = self.builder.mention(target, site);
        self.builder.application(mention, &[value])
    }

    fn other(&mut self, other: Other) -> Term {
        let member = match other {
            Other::PoisonType => &self.others.poison_type,
            Other::Once => &self.others.once,
            Other::Grow => &self.others.grow,
            Other::OfItsThread => &self.others.of_its_thread,
            Other::Unshared => &self.others.unshared,
            Other::Step => &self.others.step,
            Other::Arbitrary => &self.others.arbitrary,
        };
        self.mention_of(member)
    }

    /// The edit at this occurrence, where the change is one.
    /// The places in the scope of the binders a list of variables reads,
    /// in its order; none for any other term.
    fn lists(&self, term: Term) -> Option<Vec<usize>> {
        let Form::List { items, .. } = self.from.form(term) else {
            return None;
        };
        items
            .iter()
            .map(|item| match self.from.form(item) {
                Form::Variable(index) => self.scope.len().checked_sub(index as usize + 1),
                _ => None,
            })
            .collect()
    }

    fn edit_here(&mut self, at: usize, term: Term) -> Option<Edit> {
        if let Some(forced) = self.forced.take() {
            return Some(forced);
        }
        match &self.change {
            Change::Term { at: here, edit } if *here == at => Some(edit.clone()),
            Change::NoItemsOf { member, binders }
                if self.member == Some(*member) && self.lists(term).as_ref() == Some(binders) =>
            {
                Some(Edit::NoItems)
            }
            _ => None,
        }
    }

    fn bind(&mut self) -> Variable {
        self.bind_entry(None, None, None)
    }

    /// Opens a binder of the block, with what is known of it.
    fn bind_entry(
        &mut self,
        held: Option<(Term, Option<Class>)>,
        declared: Option<(Term, Option<Class>)>,
        value: Option<(Term, usize)>,
    ) -> Variable {
        let variable = self.builder.bind();
        self.scope.push(Entry {
            variable,
            held,
            declared,
            value,
            origin: None,
            lambdas: self.kinds.len() - self.join_bodies,
        });
        variable
    }

    /// What a scrutinee refines in its branches: the binder of a variable,
    /// none for any other term.
    fn refines(&self, scrutinee: Term) -> Option<Entry> {
        match self.from.form(scrutinee) {
            Form::Variable(index) => Some(self.scope[self.scope.len() - 1 - index as usize]),
            _ => None,
        }
    }

    fn variable_seen(&self, index: u32) -> VariableSeen {
        let length = self.scope.len();
        let entry = self.scope[length - 1 - index as usize];
        let near = (0..length.min(NEAR) as u32)
            .filter(|other| *other != index)
            .map(|other| (other, self.scope[length - 1 - other as usize]))
            .collect();
        VariableSeen { entry, near }
    }

    /// Copies a term at the depth it stands at, and first, where tries
    /// are at its occurrence, the term again with the change of each.
    pub fn term(&mut self, term: Term) -> Term {
        let at = self.next;
        // Inside an alternative the occurrences after its change are
        // numbered otherwise: it is written with no try in it.
        let tries = if self.change == Change::Nothing {
            self.tries.remove(&at).unwrap_or_default()
        } else {
            Vec::new()
        };
        let mut alternatives = Vec::with_capacity(tries.len());
        for (index, change) in tries {
            let state = (
                self.within,
                self.binder_next,
                self.root_next,
                self.argument_next,
                self.body_of,
                self.forced.clone(),
            );
            let change = std::mem::replace(&mut self.change, change);
            alternatives.push((index, self.term_here(term)));
            self.change = change;
            self.next = at;
            (
                self.within,
                self.binder_next,
                self.root_next,
                self.argument_next,
                self.body_of,
                self.forced,
            ) = state;
        }
        let written = self.term_here(term);
        for (index, alternative) in alternatives {
            self.tried[index] = Some((written, alternative));
        }
        written
    }

    fn term_here(&mut self, term: Term) -> Term {
        let within = self.within;
        self.within = Some((shape(&self.from.form(term)), 0));
        self.open.push(self.next);
        let written = self.term_within(term, within);
        self.open.pop();
        self.within = within.map(|(form, index)| (form, index + 1));
        written
    }

    fn term_within(&mut self, term: Term, within: Option<(&'static str, usize)>) -> Term {
        let at = self.next;
        self.next += 1;
        let from = self.from;
        let form = from.form(term);
        let binder = self.binder_next.take();
        let root = std::mem::replace(&mut self.root_next, false);
        let argument_of = self.argument_next.take();
        let body_of = self.body_of.take();
        if self.seen.is_some() {
            let held = match form {
                Form::Application { arguments, .. } => arguments
                    .iter()
                    .map(|argument| match from.form(argument) {
                        Form::Variable(index) => {
                            self.scope[self.scope.len() - 1 - index as usize].held
                        }
                        _ => None,
                    })
                    .collect(),
                _ => Vec::new(),
            };
            let variable = match form {
                Form::Variable(index) => Some(self.variable_seen(index)),
                _ => None,
            };
            let scrutinee = match form {
                Form::Match { scrutinee, .. } => match from.form(scrutinee) {
                    Form::Variable(index) => {
                        Some(self.scope[self.scope.len() - 1 - index as usize])
                    }
                    _ => None,
                },
                _ => None,
            };
            let runs = self.in_type == 0
                && self.in_erased_call == 0
                && self.kinds.last() == Some(&Kind::Runs);
            let parent = self.open.len().checked_sub(2).map(|index| self.open[index]);
            let seen = Seen {
                term,
                parent,
                root,
                in_constructor: self.in_constructor,
                argument_of,
                scrutinee,
                refining: self.refining.clone(),
                at,
                form,
                member: self.member,
                in_type: self.in_type > 0,
                in_field: self.in_constructor.filter(|_| self.in_binder > 0),
                in_unused: self.in_unused > 0,
                binder,
                runs,
                lambdas: self.kinds.len() - self.join_bodies,
                join: self.join_next,
                in_join: self.join_bodies > 0,
                lists: self.lists(term),
                held,
                variable,
                within,
            };
            if let Some(look) = self.seen.as_mut() {
                look(seen);
            }
        }
        let edit = self.edit_here(at, term);
        match &edit {
            Some(Edit::Poison) => return self.mention_of(&self.others.poison),
            Some(Edit::Other(other)) => return self.other(*other),
            Some(Edit::Own(member)) => return self.builder.mention(Target::Own(*member), None),
            Some(Edit::Lambda) => {
                let type_ = self.other(Other::PoisonType);
                let variable = self.builder.bind();
                let body = self.form(form, None, None);
                return self
                    .builder
                    .function(Kind::Runs, &[(variable, plain(type_))], body);
            }
            Some(Edit::Applied) => {
                let function = self.form(form, None, None);
                return self.builder.application(function, &[]);
            }
            Some(Edit::OwnSort { class, site }) if !matches!(form, Form::Function { .. }) => {
                let site = self.site(*site);
                return self.builder.sort(*class, Some(site));
            }
            Some(Edit::Grown) => {
                let inner = self.form(form, None, None);
                let grow = self.other(Other::Grow);
                return self.builder.application(grow, &[inner]);
            }
            Some(Edit::Tupled) => {
                let field = self.form(form, None, None);
                let tuple = self.builder.tuple(&[field]);
                return self.builder.projection(tuple, 0);
            }
            _ => {}
        }
        self.form(form, edit, body_of)
    }

    /// Copies a form, with the edit made at it.
    fn form(&mut self, form: Form<'b, Never>, edit: Option<Edit>, body_of: Option<Member>) -> Term {
        let from = self.from;
        match form {
            Form::Variable(index) => {
                if edit == Some(Edit::Inline) {
                    let entry = self.scope[self.scope.len() - 1 - index as usize];
                    if let Some((value, depth)) = entry.value {
                        let deeper = self.scope.split_off(depth);
                        let written = self.term(value);
                        self.scope.extend(deeper);
                        return written;
                    }
                }
                let index = match edit {
                    Some(Edit::Variable(other)) => other,
                    _ => index,
                };
                let entry = self.scope[self.scope.len() - 1 - index as usize];
                self.builder.variable(entry.variable)
            }
            Form::Mention(target, site) => {
                let target = self.target(target);
                let site = site.map(|site| self.site(site));
                let mention = self.builder.mention(target, site);
                if edit == Some(Edit::Negative) {
                    let variable = self.builder.bind();
                    let binder = plain(mention);
                    return self
                        .builder
                        .function_type(Kind::Runs, &[(variable, binder)], mention);
                }
                mention
            }
            Form::Sort(class, site) => {
                let site = site.map(|site| self.site(site));
                let class = match edit {
                    Some(Edit::SortClass(class)) => class,
                    _ => class,
                };
                self.builder.sort(class, site)
            }
            Form::FunctionType {
                kind,
                binders,
                result,
            } => {
                let kind = kind_of(kind, edit.as_ref());
                let binders = self.typed(|copy| {
                    copy.binders(
                        (0..binders.len()).map(|index| binders.get(index)),
                        edit.as_ref(),
                        None,
                    )
                });
                let captures = edit == Some(Edit::Captures);
                let mut binders = binders;
                if captures {
                    let type_ = self.other(Other::Unshared);
                    binders.push((self.builder.bind(), ghostly(type_)));
                }
                let result = match (&edit, &self.others.unit) {
                    (Some(Edit::GivesUnit), Some(unit)) => self.mention_of(unit),
                    _ => self.typed(|copy| copy.term(result)),
                };
                self.close(binders.len() - usize::from(captures));
                self.builder.function_type(kind, &binders, result)
            }
            Form::Function {
                kind,
                binders,
                body,
            } => {
                let kind = kind_of(kind, edit.as_ref());
                // Taken before the binders are copied: a function in the
                // type of one is not the join point's.
                let join = std::mem::take(&mut self.join_next);
                let mut written = self.typed(|copy| {
                    copy.binders(
                        (0..binders.len()).map(|index| binders.get(index)),
                        edit.as_ref(),
                        body_of,
                    )
                });
                if edit == Some(Edit::ExtraBinder) {
                    // A binder no term of the block reads.
                    let type_ = self.other(Other::PoisonType);
                    written.push((self.builder.bind(), plain(type_)));
                }
                if edit == Some(Edit::Captures) {
                    let type_ = self.other(Other::Unshared);
                    let variable = self.builder.bind();
                    written.push((variable, ghostly(type_)));
                    self.captured = Some(variable);
                }
                // The first lambda that runs outside a type position reads
                // the binder first: one in a type captures nothing.
                let captures = match self.captured {
                    Some(captured)
                        if !join
                            && kind == Kind::Runs
                            && !self.kinds.is_empty()
                            && self.in_type == 0 =>
                    {
                        self.captured = None;
                        Some(captured)
                    }
                    _ => None,
                };
                self.kinds.push(kind);
                self.join_bodies += usize::from(join);
                let body = match edit {
                    Some(Edit::OwnSort { class, site }) => {
                        let site = self.site(site);
                        self.builder.sort(class, Some(site))
                    }
                    Some(Edit::GivesUnit) if let Some(value) = &self.others.unit_value => {
                        self.mention_of(value)
                    }
                    _ => match captures {
                        None => self.term(body),
                        Some(captured) => {
                            let type_ = self.other(Other::Unshared);
                            let value = self.builder.variable(captured);
                            let read = self.builder.bind();
                            let body = self.term(body);
                            let statement = Bound::Bind {
                                type_,
                                mark: Some(Class::Ghost),
                                constant: false,
                                value,
                            };
                            self.builder.sequence(&[statement], &[(read, None)], body)
                        }
                    },
                };
                self.join_bodies -= usize::from(join);
                self.kinds.pop();
                self.close(binders.len());
                self.builder.function(kind, &written, body)
            }
            Form::Application {
                function,
                arguments,
            } => {
                let callee = function;
                let polarities = match self.from.form(callee) {
                    Form::Mention(target, _) => {
                        resolve(self.from, target).and_then(|(block, member)| {
                            match block.declaration(member) {
                                Some(Declaration::External { polarities, .. }) => Some(polarities),
                                _ => None,
                            }
                        })
                    }
                    _ => None,
                };
                let erased = erased_call(self.from, callee);
                let function = self.term(function);
                let mut written = Vec::new();
                self.in_erased_call += u32::from(erased);
                for (position, argument) in arguments.iter().enumerate() {
                    let unused = polarities.is_some_and(|polarities| {
                        polarities.of(position as u32) == luminus_terms::Polarity::Unused
                    });
                    self.in_unused += u32::from(unused);
                    self.argument_next = Some((callee, position));
                    written.push(self.term(argument));
                    self.in_unused -= u32::from(unused);
                }
                self.in_erased_call -= u32::from(erased);
                match edit {
                    Some(Edit::Swap { left, right }) => written.swap(left, right),
                    Some(Edit::Double { from, to }) => written[to] = written[from],
                    Some(Edit::DropArgument(dropped)) => {
                        written.remove(dropped);
                    }
                    Some(Edit::Collapse(kept)) => return written[kept],
                    Some(Edit::Unheld) => {
                        let arbitrary = self.other(Other::Arbitrary);
                        let made = self.builder.application(arbitrary, &[written[0]]);
                        if let Some(last) = written.last_mut() {
                            *last = made;
                        }
                    }
                    Some(Edit::FreshFuel {
                        maker,
                        site,
                        measure,
                    }) => {
                        let target = self.target(maker);
                        let site = site.then(|| self.builder.site());
                        let maker = self.builder.mention(target, site);
                        let measure = self.term(measure);
                        let made = self.builder.application(maker, &[measure]);
                        if let Some(last) = written.last_mut() {
                            *last = made;
                        }
                    }
                    _ => {}
                }
                self.builder.application(function, &written)
            }
            Form::Match {
                scrutinee,
                motive,
                branches,
                default,
                respects,
            } => {
                let refines = self.refines(scrutinee);
                let scrutinee = self.term(scrutinee);
                let motive = self.typed(|copy| copy.branch(motive, None));
                self.refining.push(refines);
                let mut written = Vec::new();
                for (number, branch) in branches.iter() {
                    let copied = self.branch(branch, edit.clone().map(|edit| (number, edit)));
                    let number = match edit {
                        Some(Edit::BranchNumber { from, to }) if from == number => to,
                        _ => number,
                    };
                    if edit != Some(Edit::DropBranch { number }) {
                        written.push((number, copied));
                    }
                }
                let default = default.map(|branch| self.branch(branch, None));
                let respects = respects.map(|branch| self.branch(branch, None));
                self.refining.pop();
                let respects = respects.filter(|_| edit != Some(Edit::DropRespects));
                let respects = match (respects, &edit) {
                    (None, Some(Edit::SurplusRespects)) => {
                        let names: Vec<_> = (0..3).map(|_| (self.builder.bind(), None)).collect();
                        let body = self.mention_of(&self.others.poison);
                        Some(self.builder.branch_with(&names, &[], body))
                    }
                    (respects, _) => respects,
                };
                self.builder
                    .match_respecting(scrutinee, motive, &written, default, respects)
            }
            Form::Sequence { statements, result } => {
                let mut bound = Vec::new();
                let mut names = Vec::new();
                // The statements an edit writes, which no term of the
                // block reads: they hold no binder of the copy.
                let mut written = 0;
                // The statements that take a value apart, whose rest is
                // their branch.
                let mut taking = 0;
                for (position, statement) in statements.iter().enumerate() {
                    if edit
                        == Some(Edit::StepBefore {
                            statement: position,
                        })
                    {
                        let step = self.other(Other::Step);
                        let value = self.builder.application(step, &[]);
                        let type_ = self.other(Other::PoisonType);
                        names.push((self.builder.bind(), None));
                        bound.push(Bound::Bind {
                            type_,
                            mark: None,
                            constant: false,
                            value,
                        });
                        written += 1;
                    }
                    match statement {
                        SequenceStatement::Bind {
                            type_,
                            name,
                            mark,
                            constant,
                            value,
                        } => {
                            let type_written = self.typed(|copy| copy.term(type_));
                            let type_written = if edit
                                == Some(Edit::BindType {
                                    statement: position,
                                }) {
                                self.other(Other::PoisonType)
                            } else {
                                type_written
                            };
                            let depth = self.scope.len();
                            let value_written = self.term(value);
                            let held = (from.free_range(type_) == 0).then_some((type_, mark));
                            let variable = self.bind_entry(held, None, Some((value, depth)));
                            names.push((variable, self.name(name)));
                            bound.push(Bound::Bind {
                                type_: type_written,
                                mark,
                                constant,
                                value: value_written,
                            });
                        }
                        SequenceStatement::Join {
                            type_,
                            name,
                            value,
                            ends,
                        } => {
                            // The function, or a label's entry, stands under
                            // the name too.
                            let key = match edit {
                                Some(Edit::JoinKey { statement, binder })
                                    if statement == position =>
                                {
                                    Some(Edit::Key { binder })
                                }
                                Some(Edit::JoinSuccessor {
                                    statement,
                                    binder,
                                    argument,
                                    former,
                                }) if statement == position => Some(Edit::Successor {
                                    binder,
                                    argument,
                                    former,
                                }),
                                _ => None,
                            };
                            self.forced = key.clone();
                            let type_ = self.typed(|copy| copy.term(type_));
                            let variable = self.bind();
                            names.push((variable, self.name(name)));
                            let label = matches!(ends, luminus_terms::Ends::Rest(_));
                            self.join_next = !label;
                            self.forced = key;
                            let value = self.term(value);
                            let ends = match ends {
                                // The parameters of a label are names
                                // after its own.
                                luminus_terms::Ends::Rest(parameters) => {
                                    for index in 0..parameters.len() {
                                        let variable = self.bind();
                                        names.push((variable, self.name(parameters.get(index))));
                                    }
                                    luminus_terms::JoinEnds::Rest(parameters.len() as u32)
                                }
                                _ if edit
                                    == Some(Edit::JoinOrder {
                                        statement: position,
                                    }) =>
                                {
                                    luminus_terms::JoinEnds::Order(Vec::new())
                                }
                                luminus_terms::Ends::Order(order) => {
                                    luminus_terms::JoinEnds::Order(order.to_vec())
                                }
                                luminus_terms::Ends::Waits { waits, order } => {
                                    luminus_terms::JoinEnds::Waits {
                                        waits: match edit
                                            == Some(Edit::JoinWaits {
                                                statement: position,
                                            }) {
                                            true => waits + 1,
                                            false => waits,
                                        },
                                        order: order.to_vec(),
                                    }
                                }
                                luminus_terms::Ends::Unbounded => {
                                    luminus_terms::JoinEnds::Unbounded
                                }
                            };
                            bound.push(Bound::Join { type_, value, ends });
                        }
                        SequenceStatement::Open {
                            value,
                            names: opened,
                        } => {
                            let value = self.term(value);
                            for index in 0..opened.len() {
                                let variable = self.bind();
                                names.push((variable, self.name(opened.get(index))));
                            }
                            let count = opened.len() as u32;
                            bound.push(
                                if edit
                                    == Some(Edit::OpenToTake {
                                        statement: position,
                                    })
                                {
                                    // A record is refused before the type
                                    // of the sequence is read.
                                    Bound::Take {
                                        value,
                                        type_: value,
                                        constructor: 0,
                                        count,
                                        hypotheses: Vec::new(),
                                        others: Vec::new(),
                                        default: None,
                                    }
                                } else {
                                    Bound::Open { value, count }
                                },
                            );
                        }
                        SequenceStatement::Take {
                            value,
                            type_,
                            constructor,
                            names: taken,
                            hypotheses,
                            others,
                            default,
                        } => {
                            let refines = self.refines(value);
                            let value = self.term(value);
                            // The rest of the sequence is its branch.
                            self.refining.push(refines);
                            taking += 1;
                            let type_ = self.typed(|copy| copy.term(type_));
                            let type_ = if edit
                                == Some(Edit::TakeType {
                                    statement: position,
                                }) {
                                self.other(Other::PoisonType)
                            } else {
                                type_
                            };
                            let others: Vec<(u32, Branch)> = others
                                .iter()
                                .map(|(number, branch)| (number, self.branch(branch, None)))
                                .collect();
                            let default = default.map(|branch| self.branch(branch, None));
                            let fields = taken.len() - hypotheses.len();
                            for index in 0..fields {
                                let variable = self.bind();
                                names.push((variable, self.name(taken.get(index))));
                            }
                            let mut stated = Vec::new();
                            for (at, type_) in hypotheses.iter().enumerate() {
                                stated.push(self.typed(|copy| copy.term(type_)));
                                let variable = self.bind();
                                names.push((variable, self.name(taken.get(fields + at))));
                            }
                            let constructor = match edit {
                                Some(Edit::TakeConstructor { statement, to })
                                    if statement == position =>
                                {
                                    to
                                }
                                _ => constructor,
                            };
                            bound.push(Bound::Take {
                                value,
                                type_,
                                constructor,
                                count: taken.len() as u32,
                                hypotheses: stated,
                                others,
                                default,
                            });
                        }
                    }
                }
                let result = self.term(result);
                self.refining.truncate(self.refining.len() - taking);
                self.close(names.len() - written);
                self.builder.sequence(&bound, &names, result)
            }
            Form::TupleType { binders } => {
                let binders = self.binders(
                    (0..binders.len()).map(|index| binders.get(index)),
                    None,
                    None,
                );
                self.close(binders.len());
                self.builder.tuple_type(&binders)
            }
            Form::Tuple { fields } => {
                let fields: Vec<Term> = fields.iter().map(|field| self.term(field)).collect();
                self.builder.tuple(&fields)
            }
            Form::Projection { value, field } => {
                let value = self.term(value);
                self.builder.projection(value, field)
            }
            Form::Primitive {
                primitive,
                type_,
                parts,
            } => {
                let parts: Vec<Term> = parts.iter().collect();
                let (type_, written) = match primitive {
                    // The type each states is a type, read where nothing
                    // runs, as an array's is.
                    Primitive::FieldAddress { .. }
                    | Primitive::Cut { .. }
                    | Primitive::Viewed { .. } => {
                        let written = parts.iter().map(|part| self.term(*part)).collect();
                        (self.typed(|copy| copy.term(type_)), written)
                    }
                    // The value read for its tag is read where nothing
                    // runs, as its type is.
                    Primitive::Tag => {
                        let token = self.term(parts[0]);
                        let (type_, value) =
                            self.typed(|copy| (copy.term(type_), copy.term(parts[1])));
                        (type_, vec![token, value])
                    }
                    // The values a view is at are read where nothing
                    // runs, as its type is.
                    Primitive::View => {
                        let mut written = vec![self.term(parts[0])];
                        let (type_, values) = self.typed(|copy| {
                            let values: Vec<Term> =
                                parts[1..].iter().map(|value| copy.term(*value)).collect();
                            (copy.term(type_), values)
                        });
                        written.extend(values);
                        // The view is its address alone.
                        if let Some(Edit::Collapse(kept)) = edit {
                            return written[kept];
                        }
                        (type_, written)
                    }
                    Primitive::Mend { .. } => {
                        let type_ = self.typed(|copy| copy.term(type_));
                        let mut written: Vec<Term> =
                            parts.iter().map(|part| self.term(*part)).collect();
                        if let Some(Edit::DropArgument(dropped)) = edit {
                            written.remove(dropped);
                        }
                        (type_, written)
                    }
                    Primitive::Array { .. } => {
                        let (type_, cells) =
                            self.typed(|copy| (copy.term(type_), copy.term(parts[0])));
                        let type_ = self.number_type(type_, edit.as_ref());
                        let mut written = vec![cells];
                        written.extend(parts[1..].iter().map(|item| self.term(*item)));
                        (type_, written)
                    }
                    Primitive::Sized => {
                        let (type_, statement) =
                            self.typed(|copy| (copy.term(type_), copy.term(parts[2])));
                        let cells = self.term(parts[0]);
                        let length = self.term(parts[1]);
                        (type_, vec![cells, length, statement])
                    }
                };
                let primitive = match (primitive, edit) {
                    (Primitive::Viewed { into }, Some(Edit::OtherWay)) => {
                        Primitive::Viewed { into: !into }
                    }
                    _ => primitive,
                };
                self.builder.primitive(primitive, type_, &written)
            }
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => {
                let (from, to) = self.typed(|copy| (copy.term(from), copy.term(to)));
                let proof = self.term(proof);
                let value = self.term(value);
                self.builder.cast(from, to, proof, value)
            }
            Form::Decided {
                goal,
                locals,
                certificate,
            } => {
                // The goal is a function type whose binders past the
                // locals are the hypotheses: one fewer drops the last, one
                // more is a binder no reading reads.
                let goal = match (edit.as_ref(), self.from.form(goal)) {
                    (
                        Some(Edit::FewerFacts | Edit::SurplusHypothesis),
                        Form::FunctionType {
                            kind,
                            binders,
                            result,
                        },
                    ) => self.typed(|copy| {
                        let count = binders.len() - usize::from(edit == Some(Edit::FewerFacts));
                        let mut written =
                            copy.binders((0..count).map(|index| binders.get(index)), None, None);
                        if edit == Some(Edit::SurplusHypothesis) {
                            let type_ = copy.other(Other::PoisonType);
                            written.push((copy.builder.bind(), plain(type_)));
                        }
                        let result = copy.term(result);
                        copy.close(count);
                        copy.builder
                            .function_type(kind_of(kind, None), &written, result)
                    }),
                    _ => self.typed(|copy| copy.term(goal)),
                };
                let mut words = certificate.to_vec();
                let read = luminus_terms::arithmetic::Certificate::from_words(certificate);
                if let Some(mut read) = read {
                    match edit {
                        Some(Edit::ShorterCertificate) => {
                            read.steps.pop();
                        }
                        Some(Edit::SurplusStep) => {
                            if let Some(Step::End { fact }) = read.steps.last().cloned() {
                                let added = Step::Add {
                                    parts: vec![(fact, Integer::ONE)],
                                };
                                read.steps.insert(read.steps.len() - 1, added);
                            }
                        }
                        _ => {}
                    }
                    words = read.to_words();
                }
                self.builder.decided(goal, locals, &words)
            }
            Form::Ap {
                family,
                left,
                right,
                proof,
            } => {
                let family = self.term(family);
                let left = self.term(left);
                let right = self.term(right);
                let proof = self.term(proof);
                self.builder.ap(family, left, right, proof)
            }
            Form::Number {
                type_,
                negative,
                magnitude,
            } => {
                let type_ = self.typed(|copy| copy.term(type_));
                let type_ = self.number_type(type_, edit.as_ref());
                if edit == Some(Edit::Huge) {
                    return self.builder.number(type_, negative, &[0, 0, 0, 1]);
                }
                self.builder.number(type_, negative, magnitude)
            }
            Form::Offset { type_, by, rest } => {
                let type_ = self.typed(|copy| copy.term(type_));
                let type_ = self.number_type(type_, edit.as_ref());
                let rest = self.term(rest);
                self.builder.offset(type_, by, rest)
            }
            Form::List { type_, items } => {
                let type_ = self.typed(|copy| copy.term(type_));
                let type_ = self.number_type(type_, edit.as_ref());
                let items: Vec<Term> = match edit {
                    Some(Edit::NoItems) => Vec::new(),
                    _ => items.iter().map(|item| self.term(item)).collect(),
                };
                self.builder.list(type_, &items)
            }
            Form::Unknown { unknown, .. } => match unknown {},
        }
    }

    /// The type a number or a list states, or `Poison` where the edit
    /// says.
    fn number_type(&mut self, type_: Term, edit: Option<&Edit>) -> Term {
        match edit {
            Some(Edit::NumberType) => self.other(Other::PoisonType),
            _ => type_,
        }
    }

    /// Opens a binder for each binder, after writing its type and its
    /// default under the ones before it. The binders of the body of a
    /// member know their position.
    fn binders(
        &mut self,
        binders: impl Iterator<Item = Binder>,
        edit: Option<&Edit>,
        body_of: Option<Member>,
    ) -> Vec<(Variable, Binder)> {
        let mut written = Vec::new();
        for (index, binder) in binders.enumerate() {
            self.in_binder += 1;
            self.binder_next = Some((index, binder.mark));
            let type_ = match edit {
                Some(Edit::Successor {
                    binder: changed,
                    argument,
                    former,
                }) if *changed == index => self.successor_at(binder.type_, *argument, *former),
                _ => match (self.term(binder.type_), edit) {
                    (_, Some(Edit::BinderType { binder })) if *binder == index => {
                        self.other(Other::PoisonType)
                    }
                    (type_, _) => type_,
                },
            };
            self.in_binder -= 1;
            let default = match (binder.default, edit) {
                (_, Some(Edit::Default { binder })) if *binder == index => Default::Found,
                (Default::Written, _) => Default::Written,
                (Default::Found, _) => Default::Found,
                (Default::Given(default), _) => Default::Given(self.term(default)),
            };
            let name = self.name(binder.name);
            let mark = match edit {
                Some(Edit::Mark {
                    binder: changed,
                    mark,
                }) if *changed == index => *mark,
                _ => binder.mark,
            };
            let held =
                (self.from.free_range(binder.type_) == 0).then_some((binder.type_, binder.mark));
            let variable = self.bind_entry(held, Some((binder.type_, binder.mark)), None);
            if let Some(member) = body_of {
                self.scope.last_mut().unwrap().origin = Some((member, index));
            }
            written.push((
                variable,
                Binder {
                    type_,
                    name,
                    mark,
                    constant: match edit {
                        Some(Edit::Key { binder: changed }) if *changed == index => {
                            !binder.constant
                        }
                        _ => binder.constant,
                    },
                    default,
                },
            ));
        }
        written
    }

    /// A branch, with an edit made to it where the edit names its
    /// constructor.
    fn branch(&mut self, branch: Branch, edit: Option<(u32, Edit)>) -> Branch {
        let from = self.from;
        let form = from.branch_form(branch);
        let fields = form.fields();
        let mut names = Vec::new();
        for index in 0..fields {
            let variable = self.bind();
            names.push((variable, self.name(form.names.get(index))));
        }
        let extra = matches!(edit, Some((number, Edit::ExtraField { number: changed })) if number == changed);
        if extra {
            // One name more than the fields, which nothing in the branch
            // reads: it is no binder of the block's.
            names.push((self.builder.bind(), None));
        }
        let unit = matches!(edit, Some((number, Edit::Hypothesis { number: changed })) if number == changed);
        let mut hypotheses = Vec::new();
        for (position, type_) in form.hypotheses.iter().enumerate() {
            let written = self.typed(|copy| copy.term(type_));
            let written = match (&self.others.unit, unit && position == 0) {
                (Some(unit), true) => self.mention_of(unit),
                _ => written,
            };
            hypotheses.push(written);
            let variable = self.bind();
            names.push((variable, self.name(form.names.get(fields + position))));
        }
        let body = self.term(form.body);
        let opened = fields + form.hypotheses.len();
        self.scope.truncate(self.scope.len() - opened);
        self.builder.branch_with(&names, &hypotheses, body)
    }

    /// Forgets the binders of a form whose constructor closes them.
    fn close(&mut self, count: usize) {
        self.scope.truncate(self.scope.len() - count);
    }
}

enum Event {
    Ahead(Member),
    Declare(Member),
    Close(Vec<Member>),
}

/// A binder held `ghost` of a type, with no name.
fn ghostly(type_: Term) -> Binder {
    Binder {
        mark: Some(Class::Ghost),
        ..plain(type_)
    }
}

fn plain(type_: Term) -> Binder {
    Binder {
        type_,
        name: None,
        mark: None,
        constant: false,
        default: Default::Written,
    }
}

fn kind_of(kind: Kinded<Never>, edit: Option<&Edit>) -> Kind {
    match (kind, edit) {
        (_, Some(Edit::Kind(changed))) => *changed,
        (Kinded::Is(kind), _) => kind,
        (Kinded::Waits(never), _) => match never {},
    }
}

/// The name of the variant of a form.
pub fn shape(form: &Form<'_, Never>) -> &'static str {
    match form {
        Form::Variable(_) => "Variable",
        Form::Mention(..) => "Mention",
        Form::Sort(..) => "Sort",
        Form::FunctionType { .. } => "FunctionType",
        Form::Function { .. } => "Function",
        Form::Application { .. } => "Application",
        Form::Match { .. } => "Match",
        Form::Sequence { .. } => "Sequence",
        Form::TupleType { .. } => "TupleType",
        Form::Tuple { .. } => "Tuple",
        Form::Projection { .. } => "Projection",
        Form::Primitive { primitive, .. } => match primitive {
            Primitive::FieldAddress { .. } => "FieldAddress",
            Primitive::Cut { .. } => "Cut",
            Primitive::Mend { .. } => "Mend",
            Primitive::Array { .. } => "Array",
            Primitive::Sized => "Sized",
            Primitive::View => "View",
            Primitive::Viewed { .. } => "Viewed",
            Primitive::Tag => "Tag",
        },
        Form::Cast { .. } => "Cast",
        Form::Decided { .. } => "Decided",
        Form::Ap { .. } => "Ap",
        Form::Number { .. } => "Number",
        Form::Offset { .. } => "Offset",
        Form::List { .. } => "List",
        Form::Unknown { unknown, .. } => match *unknown {},
    }
}

/// Whether a call stands where nothing runs, whatever is around it: its
/// callee is a member of an erased function type (`language/theory.md`,
/// Where marks are written). A member stated to give a proof may run: a
/// function that gives a `Unit` counts what it is given.
fn erased_call(block: &Block, callee: Term) -> bool {
    let Form::Mention(target, _) = block.form(callee) else {
        return false;
    };
    let Some((other, member)) = resolve(block, target) else {
        return false;
    };
    let Some(declaration) = other.declaration(member) else {
        return false;
    };
    matches!(
        other.form(declaration.type_()),
        Form::FunctionType {
            kind: Kinded::Is(Kind::Erased),
            ..
        }
    )
}
