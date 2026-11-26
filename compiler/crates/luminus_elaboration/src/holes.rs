//! Holes (`scratchpad/kernel-on-machine/design.md`, Holes, and A hole
//! that stands for a node): each hole is made with what it is, its
//! description, which the engine keeps beside it; a hole that stands for
//! a node has an action of its own that writes the node; and the questions
//! the checker asks of a term that is a hole are answered here, with no
//! effect.
//!
//! - **The description** (`HoleDescription`): what the hole stands for, its scope,
//!   and its type, a hole made with it; a type hole, a kind hole, a
//!   pruned hole's type and the hole of what a binding gives have none,
//!   since they are compared whole and never applied.
//! - **What a binding of a sequence gives its name** is a hole
//!   (`Stands::Binding`), made before the value's hole, which names it.
//!   The scopes after the binding bind the name to it, so a hole made
//!   after the binding is made at once, and what reads the name waits on
//!   it. The question of the value's hole has the elaborator write it
//!   (`Give`) once the checker has answered: the value, or the variable
//!   itself where the binding gives a new value, by the rule of the
//!   binding (`luminus_checker::binding_gives`), which reads only what the
//!   value runs.
//! - **A hole that stands for a node** is made by `made`, which posts
//!   `Elaborate` of it: so its node is read once, by the function of its
//!   form (`forms`), which writes one layer and fills the hole with it.
//! - **A question of a hole** (`Check` or `Infer` of its mention) reads
//!   its description, and first says what it knows: where a type is
//!   asked, the hole's type must fit it, a requirement that tells the
//!   type hole where nothing else has. It makes nothing and reads no node.
//!   - A hole that stands for a node is asked where it stands, its mention
//!     the variables of its scope in order; anywhere else is a fault of
//!     the elaborator. The question waits until the node's `Elaborate`
//!     fills the hole, and asks the checker's question of the term written
//!     there, as it was asked: whether the term is its member's whole body
//!     and what it uses are properties of where it is asked, which the
//!     question carries and the hole does not. A refusal
//!     is placed at the node. Where no type is asked, the type found is
//!     required to fit the hole's type: a hole only ever inferred, as a
//!     callee, is pruned as any other, and a prune reads its type.
//!   - A hole no node gives (what the source leaves out, a type, a pruned
//!     hole) answers its type, or the type asked, with no use: it does not
//!     wait on its value, which unification may need its type to find.
//!     What the source leaves out is a binder a call leaves out or a `_`
//!     written where a value goes, which the language finds alike
//!     (`Stands::LeftOut`).
//! - **What a node's question says its type is** (`Stands::Said`, `Says`)
//!   is decided into a hole of its own: the type asked of a lambda, a
//!   tuple, a block with no value, a block and a `match`, whose rest and
//!   motive stand for it; the type found of the value of a binding that
//!   writes no type, which a tuple and a function, checked and never
//!   inferred, say of themselves. It is written at the scope of the
//!   node's type hole, each level at a site of that hole's own, so the
//!   questions of one node (its member's rule asks its body again) say one
//!   term; a question that writes none says the value it holds, in the
//!   last stage, where none writes one (`SayValue`). A reader of names
//!   reads a type through it (`written_type`), never through a class,
//!   whose values may name a type's binders otherwise.
//! - **The count of a hole** (`Count` of its mention) is asked where the
//!   hole stands, once its typing holds. A hole that stands for a node is
//!   counted through the term written there, at the same standing, and a
//!   refusal is placed at the node, as is each use the count answers that
//!   no hole inside it placed: a fault found around it, as a path used
//!   twice where its scope closes, names the node of the use. What the source leaves out is refused
//!   where it is held at a class that runs, as the checker holds a value
//!   of its type where it stands (`held_at`): a written binder that runs
//!   is never left out, nor is a value of the program written `_`
//!   (LUS2021). One held `tracked` is counted as the token the search for
//!   tokens tells it (`tokens.rs`).
//!
//! Time: O(the scope of the hole) for each question, besides what the
//! questions it asks cost.

use luminus_checker::{
    Asked, Check, Comparison, Count, CountAsked, EntriesWrong, Hold, Infer, Scope, SolutionNode,
    Solved, SolvedHead, Source, Standing, Typed, TypingQuestion, Uses, Wrong, held_at, typed_alone,
    value_at,
};
use luminus_rules::{
    Acting, Action, ContentOrder, Datum, DecidedHole, Description, Hole, Place, Refusal, ask,
    bound, decide, description, hole, post, require, waits,
};
use luminus_structures::Handle;
use luminus_terms::{Form, SourcePlace, Term};

use crate::Elaborating;
use crate::forms::NodeForm;

/// What a hole stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum Stands {
    /// A node of the source: its statement, by its index among the
    /// statements of the file, the node, how it is read, and the names
    /// of the variables of the hole's scope.
    Node {
        statement: u32,
        node: luminus_syntax::Node,
        reading: Reading,
        locals: Locals,
    },
    /// What the source leaves out, found as the language finds a binder
    /// left out (`language/syntax.md`, What is left out): by unification,
    /// then by the stages after it. Its statement, the node it is left
    /// out at, what it is there, and the names of the variables of its
    /// scope.
    LeftOut {
        statement: u32,
        node: luminus_syntax::Node,
        left: Left,
        locals: Locals,
    },
    /// What the hole it was pruned from stands for, interned in the
    /// world: a pruned hole stands for the same.
    PrunedFrom(Handle<Stands>),
    /// The kind of the function or function type a node of a statement
    /// writes with no mark.
    Kind {
        statement: u32,
        node: luminus_syntax::Node,
        of: KindOf,
    },
    /// The type of the hole that stands for what it names, made after
    /// it, interned in the world.
    TypeOf(Handle<Stands>),
    /// The type a definition does not write: of the hole that stands for
    /// `of`, its value, the definition at `place`. It is of the sort
    /// written there. `told` where its maker tells it at once (`told`),
    /// a term of its own, which no step solves: it is decided by its rule,
    /// as a node's hole is.
    Unwritten {
        of: Handle<Stands>,
        place: luminus_terms::SourcePlace,
        told: bool,
    },
    /// What the binding the node `node` of a statement writes in a
    /// sequence gives its name, marked `mark`: its value, or a new value,
    /// as the language's rule for the binding says once the checker has
    /// checked the value (`luminus_checker::binding_gives`). Its scope binds
    /// the name with no value; the scopes after the binding bind it to
    /// this hole (`Scope::scope_given`).
    Binding {
        statement: u32,
        node: luminus_syntax::Node,
        mark: Option<luminus_terms::Class>,
    },
    /// The branch of the constructor `number` of `former` in a proof by
    /// cases of the hole that stands for `of`, interned in the world, whose
    /// fields are bound from the level `fields` (`cases.rs`): a decided
    /// hole as what the source leaves out is.
    Case {
        of: Handle<Stands>,
        former: luminus_checker::Global,
        number: u32,
        fields: u32,
    },
    /// The part `index` of the imitation of the hole `of` at `head`, which
    /// the engine makes where a rule reads `of` by its head
    /// (`Solution::part`): any rule may tell it.
    Part {
        of: Hole,
        head: SolvedHead,
        index: u32,
    },
    /// The type the question of the hole that stands for `of`, a node,
    /// says it is (`Says`), as that type is written: at the scope of the
    /// node's type hole, interned in the world. Its rules alone decide it
    /// (`say`, `say_value`), and only a reader of names reads it
    /// (`written_type`).
    Said(Handle<Stands>),
    /// A type that stands inside the node whose hole is `of`, of the sort
    /// written at `place`, which the type expected of the node decides:
    /// the rest of a block from a binding by a pattern on. Where none is
    /// expected, what is inside the node decides it.
    Within { of: Hole, place: SourcePlace },
}

/// Which question of a node says the type its names are read off
/// (`Stands::Said`): the type asked of it, where its form reads the names
/// of the type expected (a lambda, a tuple, a block with no value) or a
/// hole stands inside it for that type (a `match`'s motive; the rest of a
/// block, `Stands::Within`); the type
/// found, where it is the value of a binding that writes no type, whose
/// name is of that type: the type of its term inferred, and of a tuple,
/// which is checked and never inferred, the type its form makes
/// (`forms/tuples.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Says {
    Asked,
    Found,
}

/// What the source leaves out at a node (`Stands::LeftOut`). A binder
/// and a key are of the application the call writes in the hole `within`:
/// the node's own, or the binder the table fills by an instance applied
/// at the call (`table.rs`), so the binders of two applications written
/// at one node are two holes.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum Left {
    /// The binder of this place that the call at the node leaves out.
    Binder { index: u32, within: Hole },
    /// The key of this place that the call at the node leaves out, or asks
    /// for with `_`: chosen at compile time, the checker computes it, and
    /// it is held at no class (`language/values.md`, Constants and keys).
    Key { index: u32, within: Hole },
    /// The `_` at the node, written where a value goes, or in the place of
    /// a binder that is no key (`language/syntax.md`, Holes, `_` at a
    /// call).
    Hole,
    /// The value of the block at the node, which has none, where its type
    /// has no value with every entry left out: only a contradiction of the
    /// hypotheses in scope decides it (`language/syntax.md`, Blocks).
    NoValue,
}

/// What a kind hole is the kind of, which says what decides it: the
/// language's rule of a function type that writes no mark (`FindKind`,
/// `forms/functions.rs`), or the type expected of a function, through
/// unification.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum KindOf {
    FunctionType,
    Function,
}

/// How a node is read: as the value it writes, or as the type of the
/// value it writes, as a function written with its body is the signature
/// of its member; or as the value of a definition or a binding that
/// writes no type, whose type is found from it: it is read with no type
/// expected, whatever type it is checked against, so its node is read once,
/// and what holds it writes the type found (`Inferred`); or as the subject
/// of a step that reads its type, what stands before a postfix and what a
/// `match` or a pattern takes apart, read with no type expected too, whose
/// type nothing that holds it writes (`Subject`).
///
/// A part a form writes by the decision tree of patterns is read as one
/// too, so the form writes one layer and the checker checks it before the
/// part is written: the statements of a block from a binding by a pattern
/// on, at its place among the block's (`Rest`), and a lambda's body after
/// its parameters that are patterns, each with the level of its binder
/// (`Patterned`).
///
/// The result of a function or a function type is read as a value too,
/// with the level of its first parameter (`Result`): a bare name in its
/// tuple type is the parameter of that name given back
/// (`language/syntax.md`, Functions, The result).
///
/// A block with no value has a value still, read off its node
/// (`NoValue`): the value of the type expected with every entry left out
/// (`language/syntax.md`, Blocks; `forms/entries.rs`).
///
/// An operator of arithmetic that is an operand of a proposition over
/// numbers is read as a subject whose type is the meeting of its leaves
/// (`OverNumbers`; `language/values.md`, Propositions over numbers;
/// `forms/operators.rs`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum Reading {
    Value,
    Result(u32),
    NoValue,
    Signature,
    Inferred,
    Subject,
    OverNumbers,
    Rest(u32, Option<Handle<Ends>>),
    Patterned(Handle<Box<[(u32, luminus_syntax::Node)]>>),
    /// An end of a part whose value goes on elsewhere (`forms/joins.rs`,
    /// `ended`): the body of a loop, or a part a label follows, and each
    /// end inside it. A call of the innermost loop is the call of its join
    /// point, `name.break(e)` its exit with `e`, and any other value is
    /// handed on as `Ends` says.
    End(Handle<Ends>),
}

impl Reading {
    /// The ends of a node read as an end, or as the rest of a block that
    /// is one.
    pub(crate) fn ends(self) -> Option<Handle<Ends>> {
        match self {
            Reading::End(ends) | Reading::Rest(_, Some(ends)) => Some(ends),
            _ => None,
        }
    }
}

/// What the ends of a part hand their value on to (`Reading::End`), and
/// the innermost loop whose call or `break` is a jump there.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Ends {
    pub to: To,
    pub looping: Option<Handle<Looping>>,
}

/// Where the value at an end goes: it is the value of the loop read as a
/// value whose body it ends, since nothing after such a loop reads what it
/// writes; or it goes to the label of the level `level`, called with the
/// current values of the names `written`, interned in the world, in the
/// order of the scope, and the value where the statement it follows binds
/// it (`forms/joins.rs`, `labelled`): a statement that drops its value
/// hands on none.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum To {
    Value,
    Label {
        level: u32,
        written: Handle<Box<[luminus_syntax::Token]>>,
        value: bool,
    },
}

impl To {
    /// Whether an end hands a value on: one with none hands on the value
    /// of its type with every entry left out.
    pub(crate) fn takes_value(self) -> bool {
        match self {
            To::Value => true,
            To::Label { value, .. } => value,
        }
    }
}

/// A loop whose body is read: its node, the level of its join point's
/// name, the names of its written variables in the order of the scope,
/// interned in the world, and where it exits to.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Looping {
    pub node: luminus_syntax::Node,
    pub level: u32,
    pub written: Handle<Box<[luminus_syntax::Token]>>,
    pub exit: To,
}

/// What the source names each variable of a scope, by level. Interned in
/// the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Locals(pub(crate) luminus_structures::Handle<Box<[Local]>>);

/// A variable of a scope, as the source names it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum Local {
    /// A value, by the name the source gives it, or none, the hole of its
    /// type where the elaborator made one, over the scope before it,
    /// whether it is a key, a binder written `constant`
    /// (`language/values.md`, Constants and keys), or a write of one, and
    /// where a statement of a sequence binds it, the hole of the value that
    /// statement writes, which the search for tokens counts (`tokens.rs`).
    Value {
        name: Option<luminus_syntax::Token>,
        type_: Option<Hole>,
        key: bool,
        value: Option<Hole>,
    },
    /// A join point (`forms/joins.rs`): the node of the function or the
    /// `loop` whose join point it is, and the name it goes by there, a
    /// label or a loop's name. The join point of a function is what `self`
    /// names in its body.
    Join {
        node: luminus_syntax::Node,
        name: Option<luminus_syntax::Token>,
    },
}

impl Local {
    /// The name the source gives the variable.
    pub(crate) fn name(self) -> Option<luminus_syntax::Token> {
        match self {
            Local::Value { name, .. } | Local::Join { name, .. } => name,
        }
    }
}

/// What a hole is, as its maker says: the description it is made with
/// (`luminus_rules::hole`), which lives and dies with it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct HoleDescription {
    pub stands: Stands,
    /// Where it stands in the source, as its maker reads it off what it
    /// stands for (`Elaborating::made_at`), or a part off the hole it is a
    /// part of: what a stuck group and a fault are reported at.
    pub at: Option<Place>,
    /// Where it is read.
    pub scope: Scope,
    /// The hole that is its type; none for a type hole.
    pub type_: Option<Hole>,
    /// Where it is the value of a binding of a sequence, the hole of what
    /// the binding gives its name (`Stands::Binding`).
    pub gives: Option<DecidedHole>,
    /// The refinements in force where it was made, as the contexts its
    /// pairs are read in hold them: its scope's, or a pruned hole's origin's,
    /// since pruning writes them again over the variables it keeps. A pair
    /// read under more is what a branch taught (`rename.rs`, `sees`).
    pub under: luminus_checker::Refinements,
}

/// What the maker of a hole any rule may tell says of it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Described(pub(crate) Handle<HoleDescription>);

/// What the maker of a hole its rule alone decides says of it: a node's,
/// a binding's, a kind the language's rule finds, a type its maker tells
/// (`Stands::decided_by_its_rule`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct DescribedDecided(pub(crate) Handle<HoleDescription>);

impl<'b> Description<Elaborating<'b>> for Described {
    type Made = Hole;
    fn place(self, world: &Elaborating<'b>) -> Option<Place> {
        world.described.get(self.0).at
    }
    fn write(self, world: &Elaborating<'b>, out: &mut String) {
        world.write_description(*world.described.get(self.0), out);
    }
}

impl<'b> Description<Elaborating<'b>> for DescribedDecided {
    type Made = DecidedHole;
    fn place(self, world: &Elaborating<'b>) -> Option<Place> {
        world.described.get(self.0).at
    }
    fn write(self, world: &Elaborating<'b>, out: &mut String) {
        world.write_description(*world.described.get(self.0), out);
    }
}

/// That the node a hole stands for is written: an action, posted where
/// the hole is made, whose function is its form's (`forms`). It carries
/// the hole, the node's place and the member whose work it is, interned in
/// the world, so a conflict met under it is placed at the node by the log
/// alone, whether or not the hole's space still stands.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Elaborate {
    pub(crate) written: Handle<(DecidedHole, SourcePlace, luminus_terms::Member)>,
    /// The form of the node, its subject: the function of the form
    /// performs it.
    pub form: NodeForm,
}

impl Elaborating<'_> {
    /// The hole an `Elaborate` writes the node of, which its form decides.
    pub(crate) fn elaborated_hole(&self, action: Elaborate) -> DecidedHole {
        self.elaborations.get(action.written).0
    }

    /// The place of the node an `Elaborate` writes.
    pub fn elaborated_place(&self, action: Elaborate) -> SourcePlace {
        self.elaborations.get(action.written).1
    }

    /// The member whose work an `Elaborate` is.
    pub(crate) fn elaborated_member(&self, action: Elaborate) -> luminus_terms::Member {
        self.elaborations.get(action.written).2
    }
}

impl Action for Elaborate {
    type Owner = crate::forms::Forms;
    fn subject(self) -> Option<std::any::TypeId> {
        Some(self.form.kind())
    }
}

/// That the binding whose value is a hole gives its name what the
/// language's rule says, `Gives`: an action the question of the value's
/// hole posts once the checker has answered it, which fills the binding's
/// hole (`Stands::Binding`) with the value's hole, or with the variable
/// itself where it is a new value. Interned in the world: the binding's
/// hole, the value's, what is given and the member whose work it is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Give(pub(crate) Handle<Giving>);

/// What a `Give` carries.
pub(crate) type Giving = (
    DecidedHole,
    Hole,
    luminus_checker::Gives,
    luminus_terms::Member,
);

impl Action for Give {}

/// What a binding gives its name, written into its hole, at the scope
/// of the hole, which binds the name with no value: the mention of its
/// value's hole, made one variable out, or that variable.
#[waits]
pub(crate) fn give<'w, 'b>(
    action: Give,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let (gives, value, given, member) = *world.givings.get(action.0);
    let malformed = move || checker.member_fault(member, Wrong::Malformed);
    let binding = entry(gives.hole(), world).await;
    let written = checker.growing();
    let depth = checker.scope_depth(binding.scope);
    let term = match given {
        luminus_checker::Gives::Value => {
            let renaming: Vec<u32> = (1..depth).rev().collect();
            written.unknown(depth, value, &renaming)
        }
        luminus_checker::Gives::NewValue => written.variable(depth, 0),
    }
    .map_err(|_| malformed())?;
    decide(
        acting,
        gives,
        checker.solved(SolutionNode::Scoped(term, binding.scope)),
    )
    .await;
    Ok(())
}

/// That the hole of what a node's question says its type is
/// (`Stands::Said`) is decided: an action the question of the node's hole
/// posts (`Says`), with the node's hole and the type it says, interned in
/// the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Say(pub(crate) Handle<Saying>);

impl Action for Say {}

/// What a `Say` carries.
#[derive(Clone, Debug, luminus_rules::Identity, ContentOrder)]
pub struct Saying {
    pub(crate) hole: Hole,
    pub(crate) type_: luminus_checker::Value,
}

/// What a node's question says its type is, decided into the hole that
/// holds it (`Stands::Said`), made at the scope of the node's type hole:
/// the type written there as it stands, each hole a mention and none
/// read, so the names and the defaults of its binders are those written
/// where the type is, the same in every order, and two questions of one
/// node that say one type say one term. A question that writes no type
/// there says the value it holds, where no question writes one
/// (`SayValue`). O(the type written).
#[waits]
pub(crate) fn say<'w, 'b>(
    action: Say,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let Saying { hole: cell, type_ } = *world.sayings.get(action.0);
    let node = entry(cell, world).await;
    let Some(type_hole) = node.type_ else {
        return Ok(());
    };
    let scope = entry(type_hole, world).await.scope;
    let said = made_decided(
        acting,
        Stands::Said(world.stands.intern(node.stands)),
        scope,
        world,
    )
    .await?;
    let (under, member) = checker.scope_parts(scope);
    let reader = luminus_checker::Reader::of(checker, under).in_run(luminus_rules::region().await);
    let writing = crate::rename::Unifying::as_it_stands(reader, world);
    let depth = checker.scope_depth(scope);
    let store = reader.store();
    let variables = reader.region.freeze(
        &(0..depth)
            .map(|place| store.variable(place))
            .collect::<Vec<luminus_checker::Value>>(),
    );
    let left_out = reader.region.freeze(&vec![false; depth as usize]);
    // A type is written with each level at a site of the type hole's own:
    // a reader reads its names and none of its levels, and two questions
    // of one node, each at levels of its own, write one term. The type
    // hole itself, which a question that asks no type says, is no type
    // written.
    let own = store.hole_as_it_stands(type_) == Some(type_hole);
    let term = match writing.invert((variables, left_out), depth, type_hole) {
        _ if own => None,
        Some(inversion) => {
            let renamed = writing
                .rename(type_, inversion.under(depth))
                .await
                .map_err(|wrong| checker.member_fault(member, wrong))?;
            renamed.ok().map(|term| sited_at(term, type_hole, world))
        }
        None => None,
    };
    match term {
        Some(term) => {
            let solution = checker.solved(SolutionNode::Scoped(term, scope));
            decide(acting, said, solution).await;
        }
        // The type hole itself, or a type read where a hole stands that
        // this question reads at a value of its scope that is no variable:
        // the value it holds, where no question of the node writes one
        // (`SayValue`).
        None => post(SayValue(action.0)).await,
    }
    Ok(())
}

/// The stage of the value a node's question says its type is, where no
/// question of the node writes it at the scope of its type hole: the last,
/// after a binder's default.
pub(crate) const SAID: luminus_rules::Stage = luminus_rules::Stage(11);

/// That the hole of what a node's question says its type is holds the
/// value the question holds (`SolutionNode::Said`): a choice of the last
/// stage, in a trial given up where a question of the node wrote the type
/// (`say`), so a node whose questions read it at other levels or through
/// other holes says one type, in every order. Interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct SayValue(pub(crate) Handle<Saying>);

impl Action for SayValue {}

impl<'b> luminus_rules::Choice<Elaborating<'b>> for SayValue {
    const STAGE: luminus_rules::Stage = SAID;
    /// The hole of the node whose type it says.
    fn hole(self, world: &Elaborating<'b>) -> Option<Hole> {
        Some(world.sayings.get(self.0).hole)
    }
}

/// The value a question says a node's type is, decided into the hole that
/// holds it (`SayValue`). O(1).
#[waits]
pub(crate) fn say_value<'w, 'b>(
    action: SayValue,
    acting: Acting,
    world: &'w Elaborating<'b>,
) -> Result<(), Refusal> {
    let checker = &world.world;
    let Saying { hole: cell, type_ } = *world.sayings.get(action.0);
    let node = entry(cell, world).await;
    let Some(type_hole) = node.type_ else {
        return Ok(());
    };
    let scope = entry(type_hole, world).await.scope;
    let said = made_decided(
        acting,
        Stands::Said(world.stands.intern(node.stands)),
        scope,
        world,
    )
    .await?;
    decide(acting, said, checker.said(type_)).await;
    Ok(())
}

/// `term` with each sort and each mention of a member of another block
/// that has levels at a site of `hole`'s own (`GrowingTerms::told_site`),
/// which reads no level of the question that wrote it. A `match` and a
/// sequence, whose parts stand in branches and statements, keep theirs.
/// A loop over a stack of the nodes still to write. O(the nodes of
/// `term`).
fn sited_at(term: Term, hole: Hole, world: &Elaborating<'_>) -> Term {
    let written = world.world.growing();
    enum Visit {
        Enter(Term),
        Leave(Term, usize),
    }
    let mut stack = vec![Visit::Enter(term)];
    let mut done: Vec<Term> = Vec::new();
    while let Some(visit) = stack.pop() {
        match visit {
            Visit::Enter(at) => match written.form(at) {
                Form::Sort(class, Some(_)) => {
                    done.push(written.sort_at(class, Some(written.told_site(hole, None))));
                }
                Form::Mention(luminus_terms::Target::Imported(import), Some(_)) => {
                    let site = written.told_site(hole, Some(import));
                    done.push(
                        written.mention_at(luminus_terms::Target::Imported(import), Some(site)),
                    );
                }
                Form::Match { .. } | Form::Sequence { .. } => done.push(at),
                form => {
                    let mut parts = Vec::new();
                    form.parts(|branch| written.branch_form(branch), &mut |part, _| {
                        parts.push(part);
                    });
                    stack.push(Visit::Leave(at, parts.len()));
                    stack.extend(parts.into_iter().rev().map(Visit::Enter));
                }
            },
            Visit::Leave(at, count) => {
                let parts = done.split_off(done.len() - count);
                done.push(match count {
                    0 => at,
                    _ => written.with_parts(at, &parts).unwrap_or(at),
                });
            }
        }
    }
    done.pop().unwrap_or(term)
}

impl Elaborating<'_> {
    /// That the type of the node whose hole is `hole` is said to be
    /// `type_` (`Say`).
    pub(crate) fn said(&self, hole: Hole, type_: luminus_checker::Value) -> Say {
        Say(self.sayings.intern(Saying { hole, type_ }))
    }

    /// What the hole of the node of `at` stands for.
    pub(crate) fn at_stands(&self, at: crate::forms::At<'_>) -> Stands {
        Stands::Node {
            statement: at.index,
            node: at.node,
            reading: at.reading,
            locals: at.locals,
        }
    }

    /// Which question of a hole that stands as `stands` says the type its
    /// names are read off (`Says`); none for any other hole.
    pub(crate) fn says(&self, stands: Stands) -> Option<Says> {
        let Stands::Node {
            statement,
            node,
            reading,
            ..
        } = stands
        else {
            return None;
        };
        let kind = self.syntax.statements[statement as usize].kind(node);
        match reading {
            Reading::Inferred => Some(Says::Found),
            Reading::NoValue => Some(Says::Asked),
            Reading::Value | Reading::Result(_) | Reading::End(_) | Reading::Rest(..)
                if matches!(
                    kind,
                    luminus_syntax::NodeKind::Lambda
                        | luminus_syntax::NodeKind::Tuple
                        | luminus_syntax::NodeKind::Match
                        | luminus_syntax::NodeKind::Block
                ) =>
            {
                Some(Says::Asked)
            }
            _ => None,
        }
    }
}

/// `type_`, read where `scope` stands, with each hole at its head read
/// where the type it stands for is written (`language/syntax.md`, Tuple
/// types: types are one up to the names of their fields, and a default is
/// no part of a type): a hole its rule decides as the term its rule wrote,
/// and the type hole of a node whose question says its type (`Says`) as
/// what the question says, where the hole is mentioned with the variables
/// of its scope in place. A hole no rule decides holds no name: its value
/// is read through its class, whose head names no binder and gives none a
/// default. What a reader of the names and the defaults of a function
/// type's or a tuple type's binders reads: never a class, whose values
/// may name them otherwise, so no name follows which value came first.
/// O(the holes read through, each its term evaluated).
#[waits]
pub(crate) fn written_type<'w, 'b>(
    acting: Acting,
    (scope, type_): (Scope, luminus_checker::Value),
    world: &'w Elaborating<'b>,
) -> Result<luminus_checker::Value, Refusal> {
    Ok(type_written(acting, (scope, type_), world).await?.0)
}

/// The binders of the function type or the tuple type `type_` is, read
/// where `scope` stands and named where the type is written
/// (`written_type`): what a form whose binders it read off the type's
/// class reads their names and defaults off, once that read has found the
/// type. None where the type is written nowhere, its class alone holding
/// it, or is written as no function type and no tuple type.
#[waits]
pub(crate) fn binders_written<'w, 'b>(
    acting: Acting,
    (scope, type_): (Scope, luminus_checker::Value),
    world: &'w Elaborating<'b>,
) -> Result<Option<luminus_checker::CalleeBinders>, Refusal> {
    let checker = &world.world;
    let (written, is_written) = type_written(acting, (scope, type_), world).await?;
    if !is_written {
        return Ok(None);
    }
    let asked = checker.asked_at(scope, checker.growing().sort_at(None, None));
    if let Some(function) = luminus_checker::callee_type(asked, written, checker).await? {
        return Ok(Some(function.binders()));
    }
    Ok(
        match luminus_checker::tuple_expected(asked, written, checker).await? {
            luminus_checker::TupleExpected::Tuple(binders) => Some(binders),
            _ => None,
        },
    )
}

/// `written_type`, with whether the type is written somewhere: false where
/// a hole no rule decides stands at its head, whose class alone holds it.
#[waits]
fn type_written<'w, 'b>(
    acting: Acting,
    (scope, type_): (Scope, luminus_checker::Value),
    world: &'w Elaborating<'b>,
) -> Result<(luminus_checker::Value, bool), Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(scope);
    let reader = luminus_checker::Reader::of(checker, under).in_run(luminus_rules::region().await);
    let fault = move |wrong| checker.member_fault(member, wrong);
    let mut value = type_;
    loop {
        let Some(hole) = reader.store().hole_as_it_stands(value) else {
            return Ok((value, true));
        };
        let written = match written_of(acting, hole, world).await? {
            Written::Term(term) => luminus_checker::WrittenAs::Term(term),
            Written::Said(said) => luminus_checker::WrittenAs::Said(said),
            Written::Class => return Ok((value, false)),
        };
        let Some(read) = reader
            .read_as_written(value, written)
            .await
            .map_err(fault)?
        else {
            return Ok((value, false));
        };
        // A type said to be its own hole reads nothing more.
        if reader.store().hole_as_it_stands(read) == Some(hole) {
            return Ok((value, false));
        }
        value = read;
    }
}

/// Where the type a hole stands for is written (`written_type`).
enum Written {
    /// The term its rule decided it at, at its scope.
    Term(Term),
    /// The type a question of its node said, read where its scope stands.
    Said(luminus_checker::Value),
    /// Nowhere: its class holds it.
    Class,
}

/// Where the type `hole` stands for is written (`written_type`): a hole
/// its rule decides, at the term it was decided at; the type hole of a
/// node whose question says its type, at what it says; any other hole, in
/// its class alone.
#[waits]
fn written_of<'w, 'b>(
    acting: Acting,
    hole: Hole,
    world: &'w Elaborating<'b>,
) -> Result<Written, Refusal> {
    if hole.decided().is_some() {
        return Ok(match decided_term(hole, world).await {
            Some((term, _)) => Written::Term(term),
            None => Written::Class,
        });
    }
    let described = entry(hole, world).await;
    // The node whose type the hole stands for or stands inside, what its
    // question says of it there, and the scope of the node's type hole. A
    // node's type found is read only outside it, after its answer: what
    // stands inside it reads only the type asked. A type the node does
    // not write that stands at the node itself is read inside it too (a
    // `match`'s motive is the type of the statement it is, where nothing
    // is expected of it); one that stands apart from it is read as the
    // type found where it is a binding's, the type of the value it names,
    // and else not (a join point's binder types stand apart from its
    // body).
    let (of, says, scope) = match described.stands {
        Stands::TypeOf(of) => (of, None, described.scope),
        Stands::Unwritten {
            of,
            place,
            told: false,
        } => match world.made_at(*world.stands.get(of)).1 == Some(place) {
            true => (of, Some(Says::Asked), described.scope),
            false => (of, Some(Says::Found), described.scope),
        },
        Stands::Within { of, .. } => {
            let node = entry(of, world).await;
            let Some(type_hole) = node.type_ else {
                return Ok(Written::Class);
            };
            let scope = entry(type_hole, world).await.scope;
            (world.stands.intern(node.stands), Some(Says::Asked), scope)
        }
        _ => return Ok(Written::Class),
    };
    match (world.says(*world.stands.get(of)), says) {
        (None, _) => return Ok(Written::Class),
        (Some(said), Some(only)) if said != only => return Ok(Written::Class),
        _ => {}
    }
    let said = made_decided(acting, Stands::Said(of), scope, world).await?;
    let solved: Solved = bound(said).await;
    let checker = &world.world;
    Ok(match checker.said_type(solved) {
        Some(type_) => Written::Said(type_),
        None => match checker.solution_term_at(solved, checker.scope_depth(scope)) {
            Some(term) => Written::Term(term),
            None => Written::Class,
        },
    })
}

/// The place of a node of a statement.
pub(crate) fn place_of(statement: u32, node: luminus_syntax::Node) -> SourcePlace {
    SourcePlace {
        statement,
        node: node.word(),
    }
}

/// The type of a hole being made.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum TypeOfHole {
    /// None: it is a type hole.
    None,
    /// A type hole made with it.
    Made,
    /// A hole made before it.
    Given(Hole),
    /// A type hole made with it, which stands for the type of a definition
    /// that writes none, at the place (`Stands::Unwritten`).
    Sorted(luminus_terms::SourcePlace),
}

/// A hole made at `scope`, standing for `stands`, of the type `typed`
/// says, made with what it is; a type hole made with it is made first,
/// and names what the hole stands for. A hole that stands for a node has
/// its node written by `Elaborate`, posted here. It is made under what a
/// branch taught where it stands, the definitions of the scope left out
/// (`Scope::scope_taught`).
#[waits]
pub(crate) fn made<'w, 'b>(
    acting: Acting,
    stands: Stands,
    (scope, typed): (Scope, TypeOfHole),
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    let under = world.world.scope_taught(scope);
    made_under(acting, stands, (scope, typed, under), world).await
}

/// `made`, of a hole its caller decides itself: a binding's.
#[waits]
pub(crate) fn made_decided<'w, 'b>(
    acting: Acting,
    stands: Stands,
    scope: Scope,
    world: &'w Elaborating<'b>,
) -> Result<DecidedHole, Refusal> {
    let described = world.description(stands, scope, (None, None, world.world.scope_taught(scope)));
    Ok(decided_made(acting, described, world).await)
}

/// `made`, the hole made under the refinements `under` (`HoleDescription::under`).
#[waits]
pub(crate) fn made_under<'w, 'b>(
    acting: Acting,
    stands: Stands,
    (scope, typed, under): (Scope, TypeOfHole, luminus_checker::Refinements),
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    let stands = world.made_for(stands);
    let of = || world.stands.intern(stands);
    let type_stands = match typed {
        TypeOfHole::None | TypeOfHole::Given(_) => None,
        TypeOfHole::Made => Some(Stands::TypeOf(of())),
        TypeOfHole::Sorted(place) => Some(Stands::Unwritten {
            of: of(),
            place,
            told: false,
        }),
    };
    let type_ = match (typed, type_stands) {
        (TypeOfHole::Given(type_), _) => Some(type_),
        (_, Some(stands)) => Some(
            described_made(
                acting,
                world.description(stands, scope, (None, None, under)),
                world,
            )
            .await,
        ),
        (_, None) => None,
    };
    Ok(described_made(
        acting,
        world.description(stands, scope, (type_, None, under)),
        world,
    )
    .await)
}

/// A hole of `scope` told `term`, a term written there, that stands for
/// the type of `of`, at `place`: what a scope keeps of a variable's type
/// and a join point mentions again under a renaming (`forms/joins.rs`),
/// where the term is a node's hole, which stands only where it is
/// mentioned in place, or a binder of a loop's telescope.
#[waits]
pub(crate) fn told<'w, 'b>(
    acting: Acting,
    (of, place): (Stands, SourcePlace),
    (scope, term): (Scope, Term),
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    let of = world.stands.intern(of);
    let stands = Stands::Unwritten {
        of,
        place,
        told: true,
    };
    let cell = made_decided(acting, stands, scope, world).await?;
    let checker = &world.world;
    decide(
        acting,
        cell,
        checker.solved(SolutionNode::Scoped(term, scope)),
    )
    .await;
    Ok(cell.hole())
}

/// `hole`, or where it stands for a node, a hole of its own scope told the
/// term its form wrote there, once written: a node's hole stands only where
/// it is mentioned in place, and a join point mentions a variable's type
/// again under a renaming. A hole told a mention in place is one with the
/// hole mentioned (`luminus_checker`, `holes.rs`), so it is told what that
/// hole holds, read through each such mention.
#[waits]
pub(crate) fn renamable<'w, 'b>(
    acting: Acting,
    hole: Hole,
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    renamable_at(acting, (hole, None), world).await
}

/// `renamable`, the hole told made at `place` where one is given, else at
/// the node: two makers that say the same make one hole, which only one of
/// them may decide, so a maker that renames a hole another may rename too,
/// a label and a write inside its entry, says where it stands.
#[waits]
pub(crate) fn renamable_at<'w, 'b>(
    acting: Acting,
    (hole, place): (Hole, Option<SourcePlace>),
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    let described = entry(hole, world).await;
    let Stands::Node {
        statement, node, ..
    } = described.stands
    else {
        return Ok(hole);
    };
    let checker = &world.world;
    let depth = checker.scope_depth(described.scope);
    let mut held = hole;
    let term = loop {
        let Some((term, _)) = decided_term(held, world).await else {
            let member = checker.scope_member(described.scope);
            return Err(checker.member_fault(member, Wrong::Malformed));
        };
        match checker.growing().form(term) {
            Form::Unknown { unknown, renaming }
                if unknown.decided().is_some()
                    && renaming.len() == depth
                    && renaming
                        .iter()
                        .enumerate()
                        .all(|(level, index)| index == depth - 1 - level as u32) =>
            {
                held = unknown;
            }
            _ => break term,
        }
    };
    told(
        acting,
        (described.stands, place.unwrap_or(place_of(statement, node))),
        (described.scope, term),
        world,
    )
    .await
}

/// A hole that stands for `stands`, the value of a binding of a sequence,
/// at `scope`, of the type `type_`, a hole made before it; `gives` the
/// hole of what the binding gives its name, which the question of this
/// hole has the elaborator write (`Give`).
#[waits]
pub(crate) fn made_giving<'w, 'b>(
    acting: Acting,
    stands: Stands,
    (scope, type_, gives): (Scope, Hole, DecidedHole),
    world: &'w Elaborating<'b>,
) -> Result<Hole, Refusal> {
    let under = world.world.scope_taught(scope);
    let stands = world.made_for(stands);
    Ok(described_made(
        acting,
        world.description(stands, scope, (Some(type_), Some(gives), under)),
        world,
    )
    .await)
}

/// A hole made with `described`, of the description's type its standing
/// says (`Described`, `DescribedDecided`).
#[waits]
pub(crate) fn described_made<'w, 'b>(
    acting: Acting,
    described: HoleDescription,
    world: &'w Elaborating<'b>,
) -> Hole {
    match described.stands.decided_by_its_rule() {
        true => decided_made(acting, described, world).await.hole(),
        false => hole(acting, Described(world.described.intern(described))).await,
    }
}

/// A hole its rule alone decides, made with `described`; one that stands
/// for a node has its node written by `Elaborate`, posted here.
#[waits]
fn decided_made<'w, 'b>(
    acting: Acting,
    described: HoleDescription,
    world: &'w Elaborating<'b>,
) -> DecidedHole {
    let HoleDescription { stands, scope, .. } = described;
    let made = hole(acting, DescribedDecided(world.described.intern(described))).await;
    if let Stands::Node {
        statement, node, ..
    } = stands
    {
        post(Elaborate {
            written: world.elaborations.intern((
                made,
                place_of(statement, node),
                world.world.scope_member(scope),
            )),
            form: world.node_form(stands),
        })
        .await;
    }
    made
}

/// What the maker of `hole` said it is, of the type its maker made it
/// with.
#[waits]
pub(crate) fn entry<'w, 'b>(hole: Hole, world: &'w Elaborating<'b>) -> HoleDescription {
    entry_in(hole, &world.described).await
}

/// `entry`, read in the descriptions `described`.
#[waits]
pub(crate) fn entry_in<'w>(
    hole: Hole,
    described: &'w luminus_structures::Interned<HoleDescription>,
) -> HoleDescription {
    let handle = match hole.decided() {
        Some(_) => description::<DescribedDecided>(hole).await.0,
        None => description::<Described>(hole).await.0,
    };
    *described.get(handle)
}

/// The term `hole`, a hole its rule alone decides, was decided at, once
/// its rule has bound it, with the scope it is written at: the term its
/// rule wrote, the same in every order, where its class may hold more. A
/// term that mentions another hole with each variable in place is held as
/// that hole (`World::solved`), and read back as that mention at the
/// hole's scope. None for a hole any rule may tell, whose form only its
/// settled value gives, and for a decision that is no term.
#[waits]
pub(crate) fn decided_term<'w, 'b>(
    hole: Hole,
    world: &'w Elaborating<'b>,
) -> Option<(Term, luminus_checker::Scope)> {
    let decided = hole.decided()?;
    let solved: Solved = bound(decided).await;
    let checker = &world.world;
    match checker.solution(solved) {
        SolutionNode::Scoped(term, scope) => Some((term, scope)),
        SolutionNode::Hole(_) => {
            let scope = entry(hole, world).await.scope;
            let term = checker.solution_term_at(solved, checker.scope_depth(scope))?;
            Some((term, scope))
        }
        _ => None,
    }
}

#[waits]
pub(crate) fn infer_hole<'w, 'b>(
    question: Infer,
    world: &'w Elaborating<'b>,
) -> Result<Typed, Refusal> {
    hole_typed(world.world.inferring(question), world).await
}

#[waits]
pub(crate) fn check_hole<'w, 'b>(
    question: Check,
    world: &'w Elaborating<'b>,
) -> Result<Typed, Refusal> {
    hole_typed(world.world.checking(question), world).await
}

/// What `asked`, a question of a term that is a hole, answers: for a hole
/// that stands for a node, what the term written there answers, asked as
/// `asked` is; for any other, its type, or the type asked, which its type
/// must fit.
#[waits]
fn hole_typed<'w, 'b>(asked: Asked, world: &'w Elaborating<'b>) -> Result<Typed, Refusal> {
    let checker = &world.world;
    let Read {
        cell,
        entry,
        read,
        type_,
    } = hole_read(asked, world).await?;
    // The question stands for the node the hole stands for or was left out
    // at: what its comparison leaves to unify is said there.
    let asked = match world.made_at(entry.stands).1 {
        Some(node) => checker.standing_for(asked, node),
        None => asked,
    };
    if let (Some(type_), Some(expected)) = (type_, asked.expected()) {
        let fits = (asked.context(), type_, expected, Comparison::Fits);
        require(checker.converts(asked, fits), ()).await;
        // What the source leaves out, asked for at a type, takes a token
        // where its type is held `tracked` (`tokens.rs`), is its type's one
        // value or decided where its type is a goal (`decided.rs`), else
        // takes a hypothesis where it is a proposition (`hypothesis.rs`).
        if let Stands::LeftOut { .. } = entry.stands {
            post(world.token_asked(cell, expected)).await;
        }
        if let Stands::LeftOut { .. } | Stands::Case { .. } = entry.stands {
            post(crate::decided::Decide(world.requests.intern(
                crate::tokens::Request {
                    hole: cell,
                    type_: expected,
                },
            )))
            .await;
            post(crate::hypothesis::FromHypothesis(cell)).await;
        }
    }
    // Where no type is asked, the node's type is said to be its own type
    // hole, which a reader of names reads through its class: a branch of
    // a `match` that tells its motive is asked none.
    let says = world.says(entry.stands);
    if let (Some(Says::Asked), Some(type_)) = (says, asked.expected().or(type_)) {
        post(world.said(cell, type_)).await;
    }
    let answered = match node_of(entry) {
        Some(place) => {
            let answered = written_typed((asked, read), (cell, place, type_), world).await?;
            if says == Some(Says::Found)
                && let Some(found) = found_type((read, answered), (cell, place), world).await?
            {
                post(world.said(cell, found)).await;
            }
            answered
        }
        None => alone_typed(asked, (entry, type_), world).await?,
    };
    // The value of a binding: what the binding gives its name follows from
    // its answer, by the language's rule, and the elaborator writes it.
    if let Some(gives) = entry.gives
        && let HoleDescription {
            stands: Stands::Binding { mark, .. },
            ..
        } = crate::holes::entry(gives.hole(), world).await
    {
        let given = luminus_checker::binding_gives(checker, answered, mark);
        let giving = (gives, cell, given, asked.member());
        post(Give(world.givings.intern(giving))).await;
    }
    Ok(answered)
}

/// The hole a question of a term that is a hole asks of, as the hole's
/// question reads it: the hole, its description, the question it reads a
/// node's term with, and the value of its type where it has one.
#[derive(Clone, Copy)]
struct Read {
    cell: Hole,
    entry: HoleDescription,
    read: Asked,
    type_: Option<luminus_checker::Value>,
}

/// How `asked`, a question of a term that is a hole, reads the hole.
#[waits]
fn hole_read<'w, 'b>(asked: Asked, world: &'w Elaborating<'b>) -> Result<Read, Refusal> {
    let checker = &world.world;
    let Some((cell, entry, type_term, placed)) = mention(asked, world).await else {
        return Err(checker.fault(asked, Wrong::Malformed));
    };
    // A node's term is read where its hole's scope is: where it stands, or
    // under variables after its scope that it does not see.
    let read = match (entry.stands, placed) {
        (_, Placed::InPlace) => asked,
        (Stands::Node { .. }, Placed::Under) => {
            asked.within(checker.asked_at(entry.scope, asked.term()).context())
        }
        (Stands::Node { .. }, Placed::Elsewhere) => {
            return Err(checker.fault(asked, Wrong::Malformed));
        }
        // A token left out is counted as the token it was told, a term of
        // its scope (`token_counted`).
        (Stands::LeftOut { .. }, Placed::Under) => {
            asked.within(checker.asked_at(entry.scope, asked.term()).context())
        }
        (_, Placed::Under | Placed::Elsewhere) => asked,
    };
    let type_ = match type_term {
        Some(term) => {
            let at = asked.of_term(term, Source::Written).expecting(None);
            Some(value_at(at, term, checker).await?)
        }
        None => None,
    };
    Ok(Read {
        cell,
        entry,
        read,
        type_,
    })
}

/// What the count of uses asks of a term that is a hole (`Count`): of a
/// hole that stands for a node, the count of the term written there, at
/// the same standing, whose fault is placed at the node, and each use in
/// it placed there too, for a fault the count finds around it; any other hole
/// uses nothing, and what the source leaves out is held where nothing
/// runs (`left_out_held`).
#[waits]
pub(crate) fn count_hole<'w, 'b>(
    question: Count,
    world: &'w Elaborating<'b>,
) -> Result<Uses, Refusal> {
    let checker = &world.world;
    let CountAsked {
        typing,
        typed,
        standing,
    } = checker.count_asked(question);
    if standing == Standing::Erased {
        return Ok(Uses::default());
    }
    let asked = checker.typing_asked(typing);
    let Read {
        cell,
        entry,
        read,
        type_,
    } = hole_read(asked, world).await?;
    let Some(place) = node_of(entry) else {
        return match left_out_held(asked, (entry, typed, standing), world).await? {
            // A token left out is told the token the search for tokens takes
            // (`tokens.rs`).
            Held::Token => token_counted((cell, entry, read), standing, world).await,
            Held::Nothing => Ok(Uses::default()),
        };
    };
    let written = written_question((asked, read), (cell, place, type_), world).await?;
    // The hole's typing answered what the term written there answers.
    let uses = ask(checker.count(written, typed, standing))
        .await
        .map_err(|refused| checker.placed_at_node(refused, place))?;
    Ok(checker.placed_uses(uses, place))
}

/// The question of the term written for the hole `cell`, which stands for
/// the node at `place`, of the type `type_`, asked as `asked` is, read as
/// `read` says: in the hole's scope, standing for the node.
#[waits]
fn written_question<'w, 'b>(
    (asked, read): (Asked, Asked),
    (cell, place, type_): (Hole, SourcePlace, Option<luminus_checker::Value>),
    world: &'w Elaborating<'b>,
) -> Result<TypingQuestion, Refusal> {
    let checker = &world.world;
    let Some((term, _)) = decided_term(cell, world).await else {
        return Err(checker.fault(asked, Wrong::Malformed));
    };
    let at = checker.standing_for(read.of_term(term, Source::Written), place);
    // A tuple and a function are checked, never inferred: the type of a
    // tuple is the type expected or the one its form makes
    // (`forms/tuples.rs`), and a function's its signature
    // (`forms/joins.rs`), the hole's type.
    let expected = match (asked.expected(), checker.growing().form(term)) {
        (None, Form::Tuple { .. } | Form::Function { .. }) => type_,
        (expected, _) => expected,
    };
    Ok(match expected {
        Some(expected) => checker.check(at.expecting(Some(expected))).into(),
        None => checker.infer(at).into(),
    })
}

/// What `asked` of the hole `cell`, which stands for the node at `place`,
/// of the type `type_`, answers: what the term written there answers,
/// asked as `asked` is.
#[waits]
fn written_typed<'w, 'b>(
    (asked, read): (Asked, Asked),
    (cell, place, type_): (Hole, SourcePlace, Option<luminus_checker::Value>),
    world: &'w Elaborating<'b>,
) -> Result<Typed, Refusal> {
    let checker = &world.world;
    let written = written_question((asked, read), (cell, place, type_), world).await?;
    let expected = checker.typing_asked(written).expected();
    let answered = luminus_checker::typed(written).await;
    let answered = answered.map_err(|refused| checker.placed_at_node(refused, place))?;
    // Where no type is asked, the type found fits the hole's type, which a
    // prune of the hole reads.
    if let (Some(type_), None) = (type_, expected) {
        let found = checker.type_found(answered);
        let fits = (asked.context(), found, type_, Comparison::Fits);
        require(checker.converts(asked, fits), ()).await;
    }
    Ok(answered)
}

/// The type the term written for the node at `place` in the hole `cell`
/// is found of, read as `read` reads it, whose question answered
/// `answered` (`Says::Found`): that answer's type where no type was asked,
/// else the type its own `Infer` finds. None for a tuple and a function,
/// which are checked and never inferred: a tuple says the type it makes
/// (`forms/tuples.rs`).
#[waits]
fn found_type<'w, 'b>(
    (read, answered): (Asked, Typed),
    (cell, place): (Hole, SourcePlace),
    world: &'w Elaborating<'b>,
) -> Result<Option<luminus_checker::Value>, Refusal> {
    let checker = &world.world;
    let Some((term, _)) = decided_term(cell, world).await else {
        return Ok(None);
    };
    if let Form::Tuple { .. } | Form::Function { .. } = checker.growing().form(term) {
        return Ok(None);
    }
    if read.expected().is_none() {
        return Ok(Some(checker.type_found(answered)));
    }
    let at = checker.standing_for(read.of_term(term, Source::Written), place);
    let found = ask(checker.infer(at.expecting(None))).await;
    let found = found.map_err(|refused| checker.placed_at_node(refused, place))?;
    Ok(Some(checker.type_found(found)))
}

/// What `asked` of a hole no node gives, described `entry`, of the type
/// `type_`, answers: the type asked, or its type, with no use.
#[waits]
fn alone_typed<'w, 'b>(
    asked: Asked,
    (entry, type_): (HoleDescription, Option<luminus_checker::Value>),
    world: &'w Elaborating<'b>,
) -> Result<Typed, Refusal> {
    let checker = &world.world;
    let type_ = match (asked.expected(), type_, entry.stands) {
        (Some(expected), _, _) => expected,
        (None, Some(type_), _) => type_,
        // Where a type is written, its type is a sort written there: the
        // type a definition does not write is of the sort written at the
        // definition, where no sort of its value stands, so the sort is no
        // level its value holds; a `_` where a type goes, of the sort
        // written at it; the type of a node, which a join point's type
        // names (`forms/joins.rs`), of the sort written at the node.
        (None, None, stands) => {
            let place = match stands {
                Stands::Unwritten { place, .. } | Stands::Within { place, .. } => place,
                Stands::LeftOut {
                    statement,
                    node,
                    left: Left::Hole,
                    ..
                } => place_of(statement, node),
                Stands::TypeOf(of) => match world.made_at(*world.stands.get(of)) {
                    (Stands::Node { .. }, Some(place)) => place,
                    _ => return Err(checker.fault(asked, Wrong::Malformed)),
                },
                _ => return Err(checker.fault(asked, Wrong::Malformed)),
            };
            let sort = checker.growing().sort(None, place);
            value_at(asked.of_term(sort, Source::Written), sort, checker).await?
        }
    };
    typed_alone(asked, type_, checker).await
}

/// How a hole no node gives is held where it is counted.
enum Held {
    /// It uses nothing.
    Nothing,
    /// It is a token the search for tokens found (`tokens.rs`), which is
    /// used as the token it was told.
    Token,
}

/// What is left out, described `entry`, whose typing answered `typed`, is held where
/// nothing runs, its count asked where it stands at `standing`, where
/// something is counted: a written binder that runs is never left out,
/// nor is a value of the program written `_`; and a token left out is
/// the token the search for tokens found.
#[waits]
fn left_out_held<'w, 'b>(
    asked: Asked,
    (entry, typed, standing): (HoleDescription, Typed, Standing),
    world: &'w Elaborating<'b>,
) -> Result<Held, Refusal> {
    let checker = &world.world;
    let Stands::LeftOut {
        statement,
        node,
        left,
        ..
    } = entry.stands
    else {
        return Ok(Held::Nothing);
    };
    let type_ = checker.type_found(typed);
    let hold = held_at(asked, (type_, standing), checker).await?;
    let wrong = match (hold, left) {
        (Hold::Ghost, _) => None,
        (_, Left::Key { .. }) => None,
        (Hold::Free | Hold::Linear, Left::Binder { .. }) => {
            Some(Wrong::Entries(EntriesWrong::Count))
        }
        (Hold::Free | Hold::Linear, Left::Hole) => Some(Wrong::HoleWhereItRuns),
        // What a contradiction decides is never computed.
        (_, Left::NoValue) => None,
        (Hold::Tracked, Left::Binder { .. } | Left::Hole) => return Ok(Held::Token),
    };
    match wrong {
        Some(wrong) => {
            let place = place_of(statement, node);
            Err(checker.node_fault(asked.member(), place, wrong))
        }
        None => Ok(Held::Nothing),
    }
}

/// The count of a token left out, the hole `cell` described `entry`, read
/// as `read` says, where it stands at `standing`: the count of the token
/// it was told (`tokens.rs`), read off the head of its class once told,
/// at the node it was left out at, which a fault of the count names.
#[waits]
fn token_counted<'w, 'b>(
    (cell, entry, read): (Hole, HoleDescription, Asked),
    standing: Standing,
    world: &'w Elaborating<'b>,
) -> Result<Uses, Refusal> {
    let checker = &world.world;
    let Some(place) = world.made_at(entry.stands).1 else {
        return Err(checker.fault(read, Wrong::Malformed));
    };
    if checker.depth_of(read.context()) != checker.scope_depth(entry.scope) {
        let wrong = Wrong::Unwritten("a token left out mentioned under a renaming");
        return Err(checker.node_fault(read.member(), place, wrong));
    }
    let told: Solved = luminus_rules::head(cell).await;
    let Some(token) = checker.solution_term(told) else {
        return Err(checker.fault(read, Wrong::Malformed));
    };
    let typing: TypingQuestion = checker.infer(read.of_term(token, Source::Written)).into();
    let typed = luminus_checker::typed(typing)
        .await
        .map_err(|refused| checker.placed_at_node(refused, place))?;
    let uses = ask(checker.count(typing, typed, standing))
        .await
        .map_err(|refused| checker.placed_at_node(refused, place))?;
    Ok(checker.placed_uses(uses, place))
}

/// What the hole `asked`'s term mentions is, the mention of its type hole
/// by the same renaming, and whether it is mentioned where it stands: at
/// a context as deep as its scope, each variable of the scope in order.
#[waits]
fn mention<'w, 'b>(
    asked: Asked,
    world: &'w Elaborating<'b>,
) -> Option<(Hole, HoleDescription, Option<Term>, Placed)> {
    let checker = &world.world;
    let written = checker.growing();
    let Form::Unknown {
        unknown: cell,
        renaming,
    } = written.form(asked.term())
    else {
        return None;
    };
    let entry = entry(cell, world).await;
    let depth = checker.depth_of(asked.context());
    let indices: Vec<u32> = renaming.iter().collect();
    let identity = indices
        .iter()
        .enumerate()
        .all(|(level, &index)| index == depth - 1 - level as u32);
    let placed = match (identity, indices.len() as u32 == depth) {
        (true, true) => Placed::InPlace,
        (true, false) if checker.scope_depth(entry.scope) == indices.len() as u32 => Placed::Under,
        _ => Placed::Elsewhere,
    };
    let type_term = match entry.type_ {
        Some(type_) => Some(written.unknown(depth, type_, &indices).ok()?),
        None => None,
    };
    Some((cell, entry, type_term, placed))
}

/// Where a hole is mentioned, against its scope: where it stands, its
/// mention the variables of its scope in order; under variables after
/// its scope that it does not see, which a form binds around a part
/// written before it (`forms/patterns.rs`, a join point bound around a
/// `match` whose scrutinee is written first); or elsewhere.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Placed {
    InPlace,
    Under,
    Elsewhere,
}

impl Stands {
    /// Whether a hole that stands as this does is decided by one rule
    /// alone (`scratchpad/kernel-on-machine/design.md`, Holes: a hole only
    /// one rule decides), which unification waits on in place of solving
    /// it: a hole that stands for a node, by its form; the kind of a
    /// function type that writes no mark, by the language's rule
    /// (`FindKind`); and what a binding gives its name, by the rule for the
    /// binding (`Give`). Its maker reads it alone, to choose the type of
    /// the hole's description; every other reader reads `Hole::decided`.
    pub(crate) fn decided_by_its_rule(self) -> bool {
        matches!(
            self,
            Stands::Node { .. }
                | Stands::Unwritten { told: true, .. }
                | Stands::Kind {
                    of: KindOf::FunctionType,
                    ..
                }
                | Stands::Binding { .. }
                | Stands::Said(_)
        )
    }
}

impl Elaborating<'_> {
    /// What the maker of `hole` said, read at once from what the engine
    /// hands a reader that does not wait (`descriptions`), of the type the
    /// maker made it with.
    pub(crate) fn described_in(
        &self,
        hole: Hole,
        descriptions: luminus_rules::Descriptions<'_>,
    ) -> Option<HoleDescription> {
        let described = match hole.decided() {
            Some(_) => descriptions.of::<DescribedDecided>(hole)?.0,
            None => descriptions.of::<Described>(hole)?.0,
        };
        Some(*self.described.get(described))
    }

    /// What the maker of a hole that stands for `stands` at `scope` says
    /// of it: its type, the hole of what a binding gives where it is a
    /// binding's value, and the refinements it is made under; where it
    /// stands is read off what it stands for (`made_at`).
    pub(crate) fn description(
        &self,
        stands: Stands,
        scope: Scope,
        (type_, gives, under): (
            Option<Hole>,
            Option<DecidedHole>,
            luminus_checker::Refinements,
        ),
    ) -> HoleDescription {
        HoleDescription {
            stands,
            at: self.made_at(stands).1.map(crate::runs::place),
            scope,
            type_,
            gives,
            under,
        }
    }

    /// What a hole made to stand as `stands` does stands for: a `_` at a
    /// node is no node a form writes, but what the source leaves out there,
    /// which unification and the stages after it find.
    fn made_for(&self, stands: Stands) -> Stands {
        match stands {
            Stands::Node {
                statement,
                node,
                locals,
                ..
            } if self.syntax.statements[statement as usize].kind(node)
                == luminus_syntax::NodeKind::Hole =>
            {
                Stands::LeftOut {
                    statement,
                    node,
                    left: Left::Hole,
                    locals,
                }
            }
            _ => stands,
        }
    }
}

/// The node a hole stands for, where it stands for one.
pub(crate) fn node_of(entry: HoleDescription) -> Option<SourcePlace> {
    match entry.stands {
        Stands::Node {
            statement, node, ..
        } => Some(place_of(statement, node)),
        _ => None,
    }
}
