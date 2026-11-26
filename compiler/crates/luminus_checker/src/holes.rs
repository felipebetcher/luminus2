//! Holes in the checker's values (`scratchpad/kernel-on-machine/design.md`,
//! Holes): a term of the store that grows mentions a hole, a cell of the
//! engine, and the checker holds it only as a value that waits on it.
//!
//! - **What a hole is told** is a `SolutionNode`: another hole of its scope,
//!   a term of the store that grows under its scope, or a kind. Its value
//!   where it is mentioned is that term read under the values of its
//!   scope there; a final read follows a hole told a hole to the term at
//!   the end.
//! - **A mention evaluates** to a value that waits on the hole
//!   (`Waiting::Hole`), with the values of its scope where it stands: for
//!   each variable of the scope, the value of the variable the mention's
//!   renaming gives it.
//! - **A kind may wait on a hole**: a function type or a function whose
//!   term holds a hole for its kind evaluates to a value that waits on it
//!   (`Waiting::KindHole`), and opens to the function type or the function
//!   of the kind the hole is told (`SolutionNode::Kind`), read as a hole's head is.
//!   The rule of a function takes the kind of the type expected, and
//!   requires the hole to be that kind by requiring the value with the
//!   hole to be the value with the kind (`features/functions.rs`). The
//!   kind of a function type that writes no mark is the elaborator's to
//!   write: the checker reads only the classes the language's rule reads
//!   (`kind_read`), and checks the function type as of the kind told.
//! - **A kind at a site of the block is no hole**: a function type or a
//!   function whose term names a site (a cell that is no hole) evaluates
//!   to one of that site (`FunctionKind::Site`), and nothing that opens a
//!   value reads its kind. A reader that needs the kind asks the block
//!   (`Reader::kind`, `KindAt`) once each hole of the site's function type
//!   is told, so an attempt that never tells one is stuck on it; a
//!   comparison needs it of the block's end (`convert.rs`,
//!   `Need::KindIs`). As a part of a function type's head it is a value
//!   of no head (`SolutionNode::KindAt`), which the language's equation
//!   compares by the same need.
//! - **Its head is read** through `head`, which waits in place until the
//!   hole's class holds a head, and gives the hole's imitation: the head
//!   over a hole for each part, the same in every order (`Wanted::Hole`,
//!   `waiting.rs`). A head holds the structure alone: the head of a
//!   function type or a tuple type names no binder and gives none a
//!   default, which are no part of the type, so neither is in the key and
//!   an imitation has none; a reader of names reads them where the type
//!   is written (`luminus_elaboration`, `written_type`). What the holes
//!   read of a solution is its shape
//!   (`solution_shape`), a function of the solution alone: a term is a
//!   head over its parts where conversion compares it so, folded so that
//!   one head stands where conversion sees one value (the `Natural`'s
//!   zero and successor), a value that waits on a hole `Waits`, and a
//!   value conversion compares otherwise `Other` (an `Equal` by its row, a
//!   function by eta, a proof by its type). A head names no scope: every
//!   value of a class stands at the class's. What `with_parts` writes is
//!   read at the scope of its class (`SolutionNode::Rebuilt`), and a part
//!   under binders keeps the value it is a part of, its scope read where
//!   the equation needs it (`Binding`, `solution_scope`); a part hole of an
//!   imitation stands under the binders at the types of the part holes
//!   before it (`part_scope`). What a hole stands for is told in the space of an attempt,
//!   and another attempt may tell it another term, while the store of
//!   values is shared by every attempt: a value kept for every rule keeps
//!   what each hole it read was told, and is another reader's only where
//!   that reader reads the same (`Reads`).
//! - **A binding is a variable with its definition beside it** (form C,
//!   `scratchpad/kernel-on-machine/engine.md`, The unifier reads no
//!   absence): a scope after a binding keeps its name a variable, and
//!   what the binding gives it is a definition beside it (`scope_given`,
//!   `Learned::Defined`), which conversion opens where it needs what the
//!   variable stands for and no weak head opens. A hole's own refinements
//!   leave the definitions out (`scope_taught`), and which places of a
//!   scope are defined is read off the scope alone (`scope_defined`).
//! - **Conversion that meets a hole** with no head read, in the mode that
//!   requires (`Holes::Require`), needs the pair met to be one
//!   (`convert.rs`, `Need::Unify`), which the rule that compared requires
//!   as a question `Unify` (`features/conversion.rs`). In the mode that
//!   tells nothing (`Holes::Wait`), it reads the hole's head and waits.
//!   Two calls of one definition are compared as written only where
//!   neither mentions a hole (`mentions_hole`, a bit the store keeps with
//!   each value, `values.rs`), so that shortcut never decides one.
//!
//! Time: O(the values of a hole's scope and the variables between the
//! outermost one its mention names and the mention) to read one where it
//! is mentioned; `mentions_hole` O(1); `solution_shape` O(the parts of
//! one node, and the nodes of a chain of eliminations down to its head);
//! `solution_depth` O(1), the depth of a term kept with its node;
//! `scope_defined` and `scope_taught` O(the refinements of the scope).

use luminus_rules::{ContentOrder, Datum, Hole, Shape, waits};
use luminus_structures::{Handle, Identified, Set};
use luminus_terms::{Binder, Declaration, Form, Kind, Kinded, Known, Renaming, Target, Term};

use crate::World;
use crate::evaluate::Reader;
use crate::sources::GrownTerms;
use crate::values::{
    Closure, Elimination, Environment, FunctionKind, Head, Instance, Learned, Node, ReadUnder,
    Refinements, Source, Spine, Value, Waiting,
};
use crate::waiting::Wanted;
use crate::world::{Asked, Clock, Context, Wrong};

/// What a hole is told (`scratchpad/kernel-on-machine/design.md`, What a
/// hole is told), interned in the world, so that it crosses to the engine
/// as the word of its handle and equal solutions are one word.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum SolutionNode {
    /// Another hole, of the solved hole's scope or mentioned there with
    /// each variable in place, which is held as that hole
    /// (`World::solved`): the engine binds the two as one (`Shape::Hole`).
    Hole(Hole),
    /// A term of the store that grows, written under the scope.
    Scoped(Term, Scope),
    /// A term read at the scope of the class it is in, as deep as the
    /// number: what a head over parts writes (`World::with_parts`), the
    /// imitation of a hole and the value a class is settled at.
    Rebuilt(Term, u32),
    /// A part of a value under the binders its node opens (`Binding`),
    /// read where those binders stand.
    Bound(Term, Binding),
    /// The value it holds, of a type compared whole: a proof of the
    /// proposition its hole's type states, told by a rule that read the
    /// type as a proposition, or an argument at a binder of a type compared
    /// whole (`World::whole_arguments`). It converts with values of other
    /// heads (any two proofs of one proposition are one, a value of a
    /// record with eta is its constructor at its projections), so no rule
    /// reads one by its head. What it holds is a term, never a hole or
    /// another value compared whole (`World::solved`).
    Whole(Solved),
    /// A kind, told to a hole a function type's kind waits on.
    Kind(Kind),
    /// The kind at a site of the block, which the block whole decides
    /// (`KindAt`): a part of a function type that names one. No rule
    /// reads it by a head: the language's equation compares it, and what
    /// that needs the block's end checks (`convert.rs`, `Need::KindIs`).
    KindAt(luminus_rules::Name),
    /// Where the type a node stands at is written, as the node's
    /// questions or its form say it (`luminus_elaboration`,
    /// `Stands::Said`). It is told to a hole of its own, which no rule
    /// compares or reads by its head, and holds no value: no class meets
    /// what it holds.
    Said(Said),
}

/// Where a value is written (`Reader::written_at`): at a hole a rule
/// decided, or a term of the store that grows.
#[derive(Clone, Copy, Debug)]
pub enum WrittenAt {
    Hole(Hole),
    Term(Term),
}

/// What a `SolutionNode::Said` holds: a term of the store that grows,
/// as deep as the number, which a reader of names reads as written under
/// the outermost variables of where it reads; or the names
/// of the type's binders, what stands beside a function type's or a tuple
/// type's structure, with no scope and no levels, none where the type is
/// written nowhere but in its class.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum Said {
    Written(Term, u32),
    Names(Option<BinderNames>),
}

/// The name of each binder of a function type or a tuple type, in order,
/// and how a call that leaves it out finds it (`Said::Names`).
/// Interned in the world.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct BinderNames(Handle<Box<[NamedBinder]>>);

/// A binder as it stands beside its type's structure: the text of its
/// name, and its default.
#[derive(Clone, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct NamedBinder {
    pub name: Option<Box<str>>,
    pub default: BinderDefault,
}

/// Which default a binder writes (`luminus_terms::Default`), with no term:
/// none, `= _`, or `= e`, whose term only its type's closure reads.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum BinderDefault {
    Written,
    Found,
    Given,
}

impl BinderDefault {
    /// The default `default` writes.
    pub fn of(default: luminus_terms::Default) -> BinderDefault {
        match default {
            luminus_terms::Default::Written => BinderDefault::Written,
            luminus_terms::Default::Found => BinderDefault::Found,
            luminus_terms::Default::Given(_) => BinderDefault::Given,
        }
    }
}

/// Where a part of a value stands under binders of the value's node: the
/// value, the part's index among its parts (`Form::parts_as`), and how
/// many variables stand around the part. Its scope binds the binders at
/// the types the value writes, read where the scope is needed
/// (`World::binding_scope`), which only the language's equation does.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Binding(Handle<(Solved, u32, u32)>);

/// Where a hole is read: the context, the clock, the refinements in force
/// and the depth (`ReadUnder<()>`), with the member whose question made
/// it, which a fact of the levels its solutions need names; interned. Two
/// solutions are one only where their scopes are one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub struct Scope(Handle<(ReadUnder<()>, luminus_terms::Member)>);

/// A solution, as the engine holds it: the handle of its interned case.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct Solved(#[store] GrownTerms, Handle<SolutionNode>);

/// What a head of a solution is besides its parts, by its shape alone:
/// two values of one class stand at one scope, so a head names none.
/// Interned in the world; a head at another number of parts is another
/// head.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
pub struct SolvedHead(#[store] GrownTerms, Handle<HeadOfSolution>);

/// What a `SolvedHead` holds.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, ContentOrder)]
pub enum HeadOfSolution {
    /// A node of the store that grows, each of its parts written as the
    /// lowest sort, which stands under no binder: the same node for two
    /// terms of one head (`GrowingTerms::with_parts`), its parts as many as
    /// `Form::parts_as` lists; read where `depth` variables stand.
    Node { node: Term, depth: u32 },
    /// The `Natural` named by `natural`, zero: a number zero, or its first
    /// constructor. No part.
    Zero { natural: Target, depth: u32 },
    /// The `Natural` named by `natural`, the successor of its one part: a
    /// number above zero, an offset, or its second constructor applied, as
    /// conversion takes them as one.
    Successor { natural: Target, depth: u32 },
    /// A kind, of no part.
    Kind(Kind),
    /// A chain of applications and projections down to a variable or a
    /// member, each argument written as the lowest sort: the same chain
    /// for two terms of one head, its parts its arguments, the innermost
    /// first (`World::chain_arguments`); read where `depth` variables
    /// stand.
    Chain { chain: Term, depth: u32 },
}

impl World<'_> {
    /// What two values of `head` share (`Solution::key`): the head with
    /// its level site left out, of a sort, of a mention of a member, and
    /// of the member a chain is down to. Two values that differ there
    /// alone are one where their levels are, which conversion tells. A
    /// head holds no name and no default of a binder (`solution_shape`),
    /// so neither is in the key. The marks of a function type's and a
    /// tuple type's binders are (`binders_apart`).
    pub fn head_key(&self, head: SolvedHead) -> SolvedHead {
        let keyed = match *self.heads.get(head.1) {
            HeadOfSolution::Node { node, depth } => HeadOfSolution::Node {
                node: self.without_site(node).unwrap_or(node),
                depth,
            },
            HeadOfSolution::Chain { chain, depth } => {
                let base = self.chain_base(chain);
                match self.without_site(base) {
                    Some(bare) => HeadOfSolution::Chain {
                        chain: self.chain_on(chain, bare),
                        depth,
                    },
                    None => return head,
                }
            }
            _ => return head,
        };
        self.solved_head(keyed)
    }

    /// Whether `one` and `other` are function types or tuple types alike
    /// but for the marks of their binders and whether each is `constant`.
    /// The language takes two marks as one where they hold a value of the
    /// binder's type alike (`language/theory.md`, Where marks are written:
    /// a mark that changes nothing changes no class; `tests/equality/
    /// marks.lus`), which the class of the type says, and a head reads no
    /// class: the key keeps the marks as written, and the core takes two
    /// such types as two.
    pub(crate) fn binders_apart(&self, one: SolvedHead, other: SolvedHead) -> bool {
        let (HeadOfSolution::Node { node: one, .. }, HeadOfSolution::Node { node: other, .. }) =
            (*self.heads.get(one.1), *self.heads.get(other.1))
        else {
            return false;
        };
        let bare = |node: Term| {
            let node = self.without_site(node).unwrap_or(node);
            self.unmarked(node)
        };
        match (bare(one), bare(other)) {
            (Some(one_unmarked), Some(other_unmarked)) => {
                one_unmarked == other_unmarked
                    && self.without_site(one).unwrap_or(one)
                        != self.without_site(other).unwrap_or(other)
            }
            _ => false,
        }
    }

    /// The term `head` is written as, each part the lowest sort: a node
    /// or a chain, which reads no variable but a chain's own. None for a
    /// number and a kind, which have no site.
    pub(crate) fn head_term(&self, head: SolvedHead) -> Option<Term> {
        match *self.heads.get(head.1) {
            HeadOfSolution::Node { node, .. } => Some(node),
            HeadOfSolution::Chain { chain, .. } => Some(chain),
            _ => None,
        }
    }

    /// The head of `hole`'s imitation at the key `key` (`Solution::own`):
    /// that key at the levels `hole` is told at, a site of its own for a
    /// sort and for a mention of a member of a block that has levels, as a
    /// solution is written (`GrowingTerms::told_site`). So no read of a
    /// class's head reads which of its values came first.
    pub fn own_head(&self, hole: Hole, key: SolvedHead) -> SolvedHead {
        let key = self.head_key(key);
        let owned = match *self.heads.get(key.1) {
            HeadOfSolution::Node { node, depth } => match self.with_own_site(node, hole) {
                Some(own) => HeadOfSolution::Node { node: own, depth },
                None => return key,
            },
            HeadOfSolution::Chain { chain, depth } => {
                match self.with_own_site(self.chain_base(chain), hole) {
                    Some(own) => HeadOfSolution::Chain {
                        chain: self.chain_on(chain, own),
                        depth,
                    },
                    None => return key,
                }
            }
            _ => return key,
        };
        self.solved_head(owned)
    }

    /// `node`, a sort or a mention, with its level site left out; none
    /// where it holds none.
    fn without_site(&self, node: Term) -> Option<Term> {
        let written = self.growing();
        match written.form(node) {
            Form::Sort(class, Some(_)) => Some(written.sort_at(class, None)),
            Form::Mention(target, Some(_)) => Some(written.mention_at(target, None)),
            _ => None,
        }
    }

    /// `node`, a function type or a tuple type, its binders with no name
    /// and no default: what the language compares of them
    /// (`language/theory.md`, Conversion and equality: the names of
    /// binders, their defaults and which are implicit are not compared).
    /// Any other node as it is.
    fn unnamed(&self, node: Term) -> Term {
        self.with_binders(node, |binder| Binder {
            name: None,
            default: luminus_terms::Default::Written,
            ..binder
        })
        .unwrap_or(node)
    }

    /// `node`, a function type or a tuple type, its binders holding their
    /// types alone: no mark and not `constant` besides no name and no
    /// default; none for any other node.
    fn unmarked(&self, node: Term) -> Option<Term> {
        self.with_binders(node, |binder| Binder {
            name: None,
            mark: None,
            constant: false,
            default: luminus_terms::Default::Written,
            ..binder
        })
    }

    /// `node`, a function type or a tuple type, each of its binders as
    /// `each` writes it again; none for any other node.
    fn with_binders(&self, node: Term, each: impl Fn(Binder) -> Binder) -> Option<Term> {
        let written = self.growing();
        let again = |binders: luminus_terms::Binders<'_>| -> Vec<Binder> {
            (0..binders.len())
                .map(|index| each(binders.get(index)))
                .collect()
        };
        match written.form(node) {
            Form::FunctionType {
                kind,
                binders,
                result,
            } => Some(written.function_type(kind, &again(binders), result)),
            Form::TupleType { binders } => Some(written.tuple_type(&again(binders))),
            _ => None,
        }
    }

    /// Each part of `term`'s node that is a part of its head, with how many
    /// binders of the node stand around it, in the order `Form::parts_as`
    /// lists them: every part but a binder's default `= e` of a function
    /// type or a tuple type, which is no part of the type
    /// (`language/syntax.md`, Tuple types).
    fn head_parts(&self, term: Term, part: &mut dyn FnMut(Term, u32)) {
        let written = self.growing();
        let form = written.form(term);
        let defaults_apart = matches!(form, Form::FunctionType { .. } | Form::TupleType { .. });
        form.parts_as(
            |branch| written.branch_form(branch),
            &mut |each, under, role| {
                if !(defaults_apart && role == luminus_terms::Role::Read) {
                    part(each, under);
                }
            },
        );
    }

    /// The kind of `node`, a function type, which is a part of its head:
    /// a kind, a hole that stands for one, or a site of the block. In a
    /// head the kind is the last part, and the node holds `Kind::Runs` in
    /// its place.
    fn kind_part(&self, node: Term) -> Option<Kinded<Hole>> {
        match self.growing().form(node) {
            Form::FunctionType { kind, .. } => Some(kind),
            _ => None,
        }
    }

    /// The value of a function type's kind as a part (`kind_part`).
    fn kind_value(&self, kind: Kinded<Hole>) -> Solved {
        self.solved(match kind {
            Kinded::Is(kind) => SolutionNode::Kind(kind),
            Kinded::Waits(hole) => match hole.named() {
                Some(site) => SolutionNode::KindAt(site),
                None => SolutionNode::Hole(hole),
            },
        })
    }

    /// `node`, a function type, of the kind `kind`.
    fn with_kind(&self, node: Term, kind: Kinded<Hole>) -> Term {
        let written = self.growing();
        match written.form(node) {
            Form::FunctionType {
                binders, result, ..
            } => {
                let binders: Vec<Binder> =
                    (0..binders.len()).map(|index| binders.get(index)).collect();
                written.function_type(kind, &binders, result)
            }
            _ => node,
        }
    }

    /// `node`, a sort or a mention of a member of a block that has
    /// levels, at the site `hole` is told it at; none for any other node.
    fn with_own_site(&self, node: Term, hole: Hole) -> Option<Term> {
        let written = self.growing();
        match written.form(node) {
            Form::Sort(class, _) => {
                Some(written.sort_at(class, Some(written.told_site(hole, None))))
            }
            Form::Mention(Target::Imported(import), _)
                if written.imported(import).0.has_levels() =>
            {
                Some(written.mention_at(
                    Target::Imported(import),
                    Some(written.told_site(hole, Some(import))),
                ))
            }
            _ => None,
        }
    }

    /// What a chain of applications and projections is down to.
    fn chain_base(&self, chain: Term) -> Term {
        let written = self.growing();
        let mut at = chain;
        loop {
            match written.form(at) {
                Form::Application { function, .. } => at = function,
                Form::Projection { value, .. } => at = value,
                _ => return at,
            }
        }
    }

    /// `chain` down to `base` in place of its own, its eliminations and
    /// arguments as they are: the eliminations read down to the base, then
    /// written again over `base` from the innermost out, a loop over them.
    fn chain_on(&self, chain: Term, base: Term) -> Term {
        let written = self.growing();
        let mut eliminations = Vec::new();
        let mut at = chain;
        loop {
            match written.form(at) {
                Form::Application { function, .. } => {
                    eliminations.push(at);
                    at = function;
                }
                Form::Projection { value, .. } => {
                    eliminations.push(at);
                    at = value;
                }
                _ => break,
            }
        }
        let mut on = base;
        for &elimination in eliminations.iter().rev() {
            on = match written.form(elimination) {
                Form::Application { arguments, .. } => {
                    let arguments: Vec<Term> = arguments.iter().collect();
                    written.application(on, &arguments)
                }
                Form::Projection { field, .. } => written.projection(on, field),
                _ => unreachable!("an elimination read on the way down"),
            };
        }
        on
    }

    /// The handle of `solution`. A term that mentions a hole with each
    /// variable in place is that hole, and is held as it: the engine takes
    /// a value whose shape is a hole to be that hole's value, and joins no
    /// two classes for it (`Engine.v`, the laws of `shape_of`). So the class
    /// it is told to is the hole's, whatever makes or decides it, and no
    /// value of a class reaches the class again through a mention. A hole,
    /// and a value compared whole, held whole is itself. O(the scope's
    /// depth).
    pub fn solved(&self, solution: SolutionNode) -> Solved {
        if let SolutionNode::Whole(held) = solution
            && let SolutionNode::Hole(_) | SolutionNode::Whole(_) = self.solution(held)
        {
            return held;
        }
        let written = match solution {
            SolutionNode::Scoped(term, scope) => Some((term, Standing::Scope(scope))),
            SolutionNode::Rebuilt(term, depth) => Some((term, Standing::Depth(depth))),
            SolutionNode::Bound(term, binding) => Some((term, Standing::Binding(binding))),
            SolutionNode::Hole(_)
            | SolutionNode::Whole(..)
            | SolutionNode::Kind(_)
            | SolutionNode::KindAt(_)
            | SolutionNode::Said(_) => None,
        };
        let solution = written
            .and_then(|(term, place)| self.mentioned_in_place(term, self.standing_depth(place)))
            .map_or(solution, SolutionNode::Hole);
        Solved(GrownTerms, self.solutions.intern(solution))
    }

    /// The handle of `solution` as written: a mention in place of a hole
    /// of another scope than the one it is told at, as deep, under a
    /// refinement a branch taught there that the hole's own lacks. It is
    /// no value of that hole's class: it waits on the hole and is read at
    /// its own scope, under the refinement, by the language's equation.
    /// O(1).
    pub fn solved_as_written(&self, solution: SolutionNode) -> Solved {
        Solved(GrownTerms, self.solutions.intern(solution))
    }

    /// The case a handle holds.
    pub fn solution(&self, solved: Solved) -> SolutionNode {
        *self.solutions.get(solved.1)
    }

    /// The scope of a hole made where `asked` stands.
    pub fn scope_at(&self, asked: Asked) -> Scope {
        self.scope_where(asked.context, asked.clock, asked.member)
    }

    /// The scope of a hole made at `context`, at `clock`, by a question of
    /// `member`.
    pub(crate) fn scope_where(
        &self,
        context: crate::world::Context,
        clock: crate::world::Clock,
        member: luminus_terms::Member,
    ) -> Scope {
        let under = ReadUnder {
            subject: (),
            clock,
            refinements: self.refinements(context),
            context,
            depth: self.depth(context),
        };
        Scope(self.scopes.intern((under, member)))
    }

    /// The root of `scope`'s member, under no binder and no refinement:
    /// where a hole whose value has no scope is made.
    pub fn scope_root(&self, scope: Scope) -> Scope {
        self.scope_under(scope, Context::EMPTY)
    }

    /// The scope `scope` is, at `context` in place of its own: where a
    /// hole is made under binders.
    pub fn scope_under(&self, scope: Scope, context: crate::world::Context) -> Scope {
        let (under, member) = self.scope_parts(scope);
        self.scope_where(context, under.clock, member)
    }

    /// The scope under one more variable, of the type `type_`, its binder
    /// written with `mark`, which no binding gives a value.
    pub fn scope_bound(
        &self,
        scope: Scope,
        type_: crate::values::Value,
        mark: Option<luminus_terms::Class>,
    ) -> Scope {
        let (under, member) = self.scope_parts(scope);
        let context = self.with_mark(self.bound(under.context, type_), mark);
        self.scope_where(context, under.clock, member)
    }

    /// The mark written on the binder of the variable of `level` in
    /// `scope`.
    pub fn scope_mark(&self, scope: Scope, level: u32) -> Option<luminus_terms::Class> {
        let context = self.scope_parts(scope).0.context;
        self.variable_node(context, level)
            .and_then(|node| node.mark)
    }

    /// The scope under one more variable, of the type `type_`, its binder
    /// written with `mark`, which a binding defines as the value of the
    /// hole `given`, whose scope is the one `scope_bound` makes: the
    /// variable stays a variable, and the mention of `given` there is its
    /// definition beside it (`Learned::Defined`), which conversion opens
    /// where it needs what the variable stands for. What a binding gives
    /// its name, its value or a new value, is known once the checker has
    /// checked the value (`binding_gives`), and what opens the definition
    /// waits on `given` until then.
    pub fn scope_given(
        &self,
        scope: Scope,
        (type_, mark): (crate::values::Value, Option<luminus_terms::Class>),
        given: Hole,
    ) -> Scope {
        let (under, member) = self.scope_parts(scope);
        let bound = self.with_mark(self.bound(under.context, type_), mark);
        let definition = self.store.value(Node::Waits {
            head: Waiting::Hole {
                hole: given,
                scope: self.environment(bound),
            },
            spine: Spine::NONE,
        });
        let level = self.depth(under.context);
        let refinements = self
            .store
            .define(self.refinements(bound), level, definition);
        self.scope_where(self.refine(bound, refinements), under.clock, member)
    }

    /// For each variable of `scope`, by level, whether the scope holds a
    /// binding's definition beside it (`scope_given`). O(the refinements
    /// of the scope).
    pub fn scope_defined(&self, scope: Scope) -> Vec<bool> {
        let mut defined = vec![false; self.scope_depth(scope) as usize];
        for (level, _, learned) in self.store.refinement_values(self.scope_refinements(scope)) {
            if learned == Learned::Defined
                && let Some(place) = defined.get_mut(level as usize)
            {
                *place = true;
            }
        }
        defined
    }

    /// The refinements of `scope` a branch taught, the definitions left
    /// out: what a hole made at `scope` is made under (`Hole::under`).
    /// O(the refinements of the scope).
    pub fn scope_taught(&self, scope: Scope) -> Refinements {
        self.store.taught(self.scope_refinements(scope))
    }

    /// The values of the variables of `scope`, where it is read: each
    /// variable itself, or what a binding gives it.
    pub fn scope_environment(&self, scope: Scope) -> Environment {
        self.environment(self.scope_parts(scope).0.context)
    }

    /// How many variables `scope` binds.
    pub fn scope_depth(&self, scope: Scope) -> u32 {
        self.depth(self.scope_parts(scope).0.context)
    }

    /// Whether `inner` holds every refinement a branch taught that `outer`
    /// holds: what it taught is `outer`'s, or `outer`'s with more learned
    /// after. A definition is no refinement a branch taught, so neither's
    /// is read. O(the refinements of the two).
    pub fn refinements_extend(&self, inner: Refinements, outer: Refinements) -> bool {
        let outer = self.store.taught(outer);
        let mut at = self.store.taught(inner);
        loop {
            if at == outer {
                return true;
            }
            match at.0 {
                Some(node) => at = self.store.refinements.get(node).rest,
                None => return false,
            }
        }
    }

    /// The refinements in force where a hole of `scope` is read, the
    /// definitions of its bindings among them.
    pub fn scope_refinements(&self, scope: Scope) -> Refinements {
        self.scope_parts(scope).0.refinements
    }

    /// The member whose question made a hole of `scope`.
    pub fn scope_member(&self, scope: Scope) -> luminus_terms::Member {
        self.scope_parts(scope).1
    }

    pub fn scope_parts(&self, scope: Scope) -> (ReadUnder<()>, luminus_terms::Member) {
        *self.scopes.get(scope.0)
    }

    /// The question of `term`, a term of the store that grows, where a hole
    /// of `scope` is read: as a type, where nothing is counted.
    pub fn asked_at(&self, scope: Scope, term: Term) -> Asked {
        let (under, member) = *self.scopes.get(scope.0);
        Asked {
            term,
            source: Source::Written,
            context: under.context,
            expected: None,
            member,
            clock: under.clock,
            whole: None,
            node: None,
        }
    }

    /// What the holes read of `solved` (`Solution::shape`), off the value
    /// alone, with no wait; what it says of a value never changes. A hole
    /// (and so a term that mentions one with each variable in place,
    /// `World::solved`) is `Shape::Hole`, a kind a head of no part, a proof
    /// `Other`. A term is read at its node as written, no hole read
    /// through, and folded so that one head stands where conversion sees
    /// one value:
    /// - a mention of a hole any other way is `Shape::Waits`, and so is a
    ///   chain of eliminations down to one, and a call that may open to one;
    /// - a number of the `Natural`, an offset of it, and its constructors
    ///   are `Zero`, or the `Successor` of one part, the value one less; a
    ///   number above zero is a leaf (`Shape::Leaf`), its part the number
    ///   one less written at no scope, one value for each number and
    ///   depth, so that no walk of the engine goes down its digits one at
    ///   a time;
    /// - a chain of applications and projections down to a variable, or
    ///   to a member whose call conversion keeps as written (of a `type`,
    ///   a constructor, a declared former; `CallOfMember::Stays`), is a
    ///   head that keeps the chain, over its arguments, the innermost
    ///   first (`HeadOfSolution::Chain`): a function position is never a
    ///   part, so the head rebuilt over holes is that head again, never a
    ///   call of a hole, which waits;
    /// - a variable, a mention alone of a member whose call does not open,
    ///   a sort, a function type, a tuple type, a tuple, any other number and
    ///   a list are each a head
    ///   over the parts `Form::parts_as` lists, pushed in order, a part
    ///   that mentions a hole with each variable in place written as the
    ///   hole, and a part under binders of the node a `Bound` value; a
    ///   function type's kind is its last part (`kind_part`), a kind, the
    ///   hole that stands for one, or a site of the block, which is
    ///   `Shape::Other`. The head of a function type or a tuple type names
    ///   no binder and gives none a default, and a default `= e` is no
    ///   part (`head_parts`): what is no part of the type stays with the
    ///   value written, and an imitation has none;
    /// - every other term is `Shape::Other`, compared by the language's
    ///   equation alone: an `Equal`, which conversion compares by its row
    ///   (`equality.rs`); a function, which it compares by eta; a proof
    ///   the checker decided; a call that opens, of the block in work or
    ///   of a definition, held shut or not, and a mention of such a member
    ///   alone, which conversion unfolds as it does the call; a call of an
    ///   `external` function, which conversion computes where its result
    ///   names its value (`CallOfMember::Computed`); each `Waits` where it
    ///   mentions a hole; a `match` and a sequence.
    ///
    /// O(the parts of one node, the nodes of a chain of eliminations, and
    /// the digits of a number).
    pub fn solution_shape(&self, solved: Solved, parts: &mut Vec<Solved>) -> Shape<SolvedHead> {
        let (term, place) = match self.solution(solved) {
            SolutionNode::Hole(hole) => return Shape::Hole(hole),
            SolutionNode::Kind(kind) => {
                return Shape::Head(self.solved_head(HeadOfSolution::Kind(kind)));
            }
            SolutionNode::Whole(..) | SolutionNode::KindAt(_) | SolutionNode::Said(_) => {
                return Shape::Other;
            }
            SolutionNode::Scoped(term, scope) => (term, Standing::Scope(scope)),
            SolutionNode::Rebuilt(term, depth) => (term, Standing::Depth(depth)),
            SolutionNode::Bound(term, binding) => (term, Standing::Binding(binding)),
        };
        let depth = self.standing_depth(place);
        let written = self.growing();
        let head = match self.term_shape(term, (depth, self.root_scope(place))) {
            TermShape::Waits => return Shape::Waits,
            TermShape::Other => return Shape::Other,
            TermShape::Zero(natural) => HeadOfSolution::Zero { natural, depth },
            TermShape::Successor(natural, predecessor) => {
                parts.push(self.part_value(solved, (place, depth), (predecessor, 0, 0)));
                HeadOfSolution::Successor { natural, depth }
            }
            TermShape::Number(natural, predecessor) => {
                // The number one less reads nothing of where it stands:
                // one value for each number and depth.
                parts.push(self.solved(SolutionNode::Rebuilt(predecessor, depth)));
                let head = HeadOfSolution::Successor { natural, depth };
                return Shape::Leaf(self.solved_head(head));
            }
            TermShape::Chain => {
                let arguments = self.chain_arguments(term);
                let whole = self.whole_arguments(term);
                for (index, argument) in arguments.iter().enumerate() {
                    let index_of = u32::try_from(index).expect("fewer than 2^32 parts");
                    let part = self.part_value(solved, (place, depth), (*argument, index_of, 0));
                    parts.push(match whole.get(index) {
                        Some(true) => self.solved(SolutionNode::Whole(part)),
                        _ => part,
                    });
                }
                let lowest = written.sort_at(None, None);
                let chain = self.chain_with(term, &vec![lowest; arguments.len()]);
                HeadOfSolution::Chain { chain, depth }
            }
            TermShape::Node => {
                let mut index = 0;
                self.head_parts(term, &mut |part, under| {
                    parts.push(self.part_value(solved, (place, depth), (part, index, under)));
                    index += 1;
                });
                let lowest = written.sort_at(None, None);
                let mut node = written
                    .with_parts(self.unnamed(term), &vec![lowest; index as usize])
                    .expect("a head is a form `with_parts` writes");
                if let Some(kind) = self.kind_part(term) {
                    parts.push(self.kind_value(kind));
                    node = self.with_kind(node, Kinded::Is(Kind::Runs));
                }
                HeadOfSolution::Node { node, depth }
            }
        };
        Shape::Head(self.solved_head(head))
    }

    /// The part `index` of `around`, `part` as written, standing `under`
    /// binders of `around`'s node: the hole it mentions with each variable
    /// in place, else the term where `around` stands, or under the
    /// binders.
    fn part_value(
        &self,
        around: Solved,
        (place, depth): (Standing, u32),
        (part, index, under): (Term, u32, u32),
    ) -> Solved {
        self.solved(match (under, place) {
            (0, Standing::Scope(scope)) => SolutionNode::Scoped(part, scope),
            (0, Standing::Depth(depth)) => SolutionNode::Rebuilt(part, depth),
            (0, Standing::Binding(binding)) => SolutionNode::Bound(part, binding),
            _ => SolutionNode::Bound(
                part,
                Binding(self.bindings.intern((around, index, depth + under))),
            ),
        })
    }

    /// The scope a value of a class names at once: its own, or for a part
    /// under binders, the scope of the value it is a part of; none for a
    /// term a head over parts wrote.
    fn root_scope(&self, place: Standing) -> Option<Scope> {
        let mut at = place;
        loop {
            match at {
                Standing::Scope(scope) => return Some(scope),
                Standing::Depth(_) => return None,
                Standing::Binding(binding) => {
                    at = match self.solution_written(self.binding_parts(binding).0) {
                        SolutionNode::Scoped(_, scope) => Standing::Scope(scope),
                        SolutionNode::Bound(_, binding) => Standing::Binding(binding),
                        _ => return None,
                    }
                }
            }
        }
    }

    /// What the variable `index` binders out of a term `depth` deep is to
    /// the holes, read off `root`, the scope the value names, at once: a
    /// variable a branch taught a value is `Other`, compared by conversion
    /// through the refinement; one a binding defines is the mention of the
    /// binding's hole, so it waits (`scope_given`); a proof, by its binder's
    /// mark or the former its type names, is `Other`; any other a head. A
    /// variable bound inside the value, or of a value that names no scope,
    /// is a head.
    fn variable_shape(&self, index: u32, (depth, root): (u32, Option<Scope>)) -> TermShape {
        let Some(scope) = root else {
            return TermShape::Node;
        };
        let Some(level) = (depth - 1).checked_sub(index) else {
            return TermShape::Node;
        };
        let around = self.scope_depth(scope);
        if level >= around {
            return TermShape::Node;
        }
        let refinements = self.scope_refinements(scope);
        if self.store.refined(refinements, level).is_some() {
            return TermShape::Other;
        }
        if self.store.defined(refinements, level).is_some() {
            return TermShape::Waits;
        }
        let context = self.scope_parts(scope).0.context;
        let proposition = self.scope_mark(scope, level) == Some(luminus_terms::Class::Proposition)
            || self
                .type_of(context, around - 1 - level)
                .is_some_and(|type_| self.proposition_at_once(type_));
        match proposition {
            true => TermShape::Other,
            false => TermShape::Node,
        }
    }

    /// Whether `type_`, as it stands, is a former another block declares
    /// a proposition: `Equal`, or one whose type ends in a sort of the
    /// class `Proposition`. False where that is not read at once.
    fn proposition_at_once(&self, type_: crate::values::Value) -> bool {
        let global = match self.store.node_as_it_stands(type_) {
            Node::Rigid { global, .. }
            | Node::Waits {
                head: Waiting::Head(Head::Global(global, _)),
                ..
            } => global,
            _ => return false,
        };
        self.former_is_proposition(global)
    }

    /// Whether a value of `type_`, a type written in `source`, that is no
    /// constructor's converts with values of other heads: a proof, a value
    /// of a type of one value, and one of a tuple type or a record that
    /// has eta, which converts with its constructor applied to its
    /// projections (`language/theory.md`, Eta, Propositions). Such a value
    /// is no head beside a constructor or another of its type, as a
    /// function is none beside a lambda: the language's equation compares
    /// it. Read at once, off the declarations of other blocks: a
    /// proposition and a token former have one value; a record that does
    /// not hold itself has eta, and one value where each field has one; a
    /// tuple type has eta, and one value where each field has one; a
    /// function type has one value where its result has. False where it
    /// is not read at once: of a type that is a variable or a hole, or a
    /// `type` of the block in work. A loop over the types still to read,
    /// each with what it is asked; a `type` met again inside its own
    /// fields has no value built of them, and so not one
    /// (`features/properties/one_value.rs`). O(the types read, and the
    /// fields of the records they name).
    fn written_compared_whole(&self, type_: (Source, Term)) -> bool {
        let mut pending = vec![(type_, Whole::Eta)];
        let mut seen: Vec<crate::values::Global> = Vec::new();
        while let Some(((source, at), whole)) = pending.pop() {
            match self.source(source).form(at) {
                Form::TupleType { binders } => {
                    if whole == Whole::OneValue {
                        pending
                            .extend((0..binders.len()).map(|index| {
                                ((source, binders.get(index).type_), Whole::OneValue)
                            }));
                    }
                }
                Form::FunctionType { result, .. } => {
                    pending.push(((source, result), Whole::OneValue));
                }
                _ => {
                    let Some(former) = self.former_named(source, at) else {
                        return false;
                    };
                    if self.former_is_proposition(former) || self.token_former_at_once(former) {
                        continue;
                    }
                    let Some((record, (declared, source))) = self.record_at_once(former) else {
                        return false;
                    };
                    if record.holds_itself {
                        return false;
                    }
                    if whole == Whole::Eta {
                        continue;
                    }
                    if seen.contains(&former) {
                        return false;
                    }
                    seen.push(former);
                    if let Form::FunctionType { binders, .. } =
                        self.source(source).form(declared.type_())
                    {
                        let parameters = binders.len() - record.fields;
                        pending
                            .extend((parameters..binders.len()).map(|index| {
                                ((source, binders.get(index).type_), Whole::OneValue)
                            }));
                    }
                }
            }
        }
        true
    }

    /// The record the former `global` of another block declares, with its
    /// constructor's declaration, read at once; none for any other former.
    fn record_at_once(
        &self,
        global: crate::values::Global,
    ) -> Option<(crate::evaluate::Record, (Declaration, Source))> {
        let former_declared = self.declaration_at_once(global)?;
        let &[constructor] = self.source(global.source).constructors(global.member) else {
            return None;
        };
        let constructor = crate::values::Global {
            source: global.source,
            member: constructor,
        };
        let declared = self.declaration_at_once(constructor)?;
        let record = self.record(global, former_declared, declared)?;
        Some((record, declared))
    }

    /// Whether the former `global` of another block is a token's, of one
    /// value, read at once: an `external` whose type ends in `tracked
    /// Type`, none of whose binders has that sort
    /// (`features/properties/one_value.rs`).
    fn token_former_at_once(&self, global: crate::values::Global) -> bool {
        let Some((Declaration::External { type_, .. }, source)) = self.declaration_at_once(global)
        else {
            return false;
        };
        let terms = self.source(source);
        let tracked = |at: Term| {
            matches!(
                terms.form(at),
                Form::Sort(Some(luminus_terms::Class::Tracked), _)
            )
        };
        let mut at = type_;
        loop {
            match terms.form(at) {
                Form::FunctionType {
                    binders, result, ..
                } => {
                    if (0..binders.len()).any(|index| tracked(binders.get(index).type_)) {
                        return false;
                    }
                    at = result;
                }
                _ => return tracked(at),
            }
        }
    }

    /// The former a type written in `source` names at its head, under
    /// its applications.
    fn former_named(&self, source: Source, type_: Term) -> Option<crate::values::Global> {
        let terms = self.source(source);
        let mut at = type_;
        while let Form::Application { function, .. } = terms.form(at) {
            at = function;
        }
        match terms.form(at) {
            Form::Mention(Target::Own(member), _) => Some(crate::values::Global {
                source: source.members(),
                member,
            }),
            Form::Mention(Target::Imported(import), _) => {
                let (block, member) = terms.imported(import);
                Some(crate::values::Global {
                    source: self.store.source(block),
                    member,
                })
            }
            _ => None,
        }
    }

    /// Whether the former `global` of another block is a proposition: the
    /// `Equal`, or a `type` whose type ends in a sort of the class
    /// `Proposition`, read off its declaration at once.
    fn former_is_proposition(&self, global: crate::values::Global) -> bool {
        if matches!(
            self.source(global.source).known(global.member),
            Some(Known::Equal { .. })
        ) {
            return true;
        }
        let Some((Declaration::Former { type_, .. }, source)) = self.declaration_at_once(global)
        else {
            return false;
        };
        let terms = self.source(source);
        let mut at = type_;
        loop {
            match terms.form(at) {
                Form::FunctionType { result, .. } => at = result,
                Form::Sort(class, _) => return class == Some(luminus_terms::Class::Proposition),
                _ => return false,
            }
        }
    }

    /// Whether the member `target` names gives a proof at once: stated to
    /// give one at any arguments (`gives_proof`), or a constructor of a
    /// former that is a proposition. Read for a member of another block.
    fn gives_proof_at_once(&self, target: Target) -> bool {
        let Some((global, declaration)) = self.declared_at_once(target) else {
            return false;
        };
        if self.source(global.source).gives_proof(global.member) {
            return true;
        }
        match declaration {
            Declaration::Constructor { former, .. } => {
                self.former_is_proposition(crate::values::Global {
                    source: global.source,
                    member: former,
                })
            }
            _ => false,
        }
    }

    /// How many variables stand where a value stands.
    fn standing_depth(&self, place: Standing) -> u32 {
        match place {
            Standing::Scope(scope) => self.scope_depth(scope),
            Standing::Depth(depth) => depth,
            Standing::Binding(binding) => self.bindings.get(binding.0).2,
        }
    }

    /// `head` over `parts`: its node written over each part's term, a part
    /// that is a hole written as its mention with each variable in place,
    /// read at the scope of the class it is told to (`Rebuilt`). O(the
    /// parts).
    pub fn with_parts(&self, head: SolvedHead, parts: &[Solved]) -> Solved {
        let written = self.growing();
        let term_of = |part: Solved, depth: u32| {
            self.solution_term_at(part, depth)
                .expect("a part of a head is a hole or a term")
        };
        match *self.heads.get(head.1) {
            HeadOfSolution::Kind(kind) => self.solved(SolutionNode::Kind(kind)),
            HeadOfSolution::Zero { natural, depth } => {
                let natural = written.mention_at(natural, None);
                self.solved(SolutionNode::Rebuilt(
                    written.number(natural, false, &[]),
                    depth,
                ))
            }
            HeadOfSolution::Successor { natural, depth } => {
                let natural = written.mention_at(natural, None);
                let predecessor = term_of(parts[0], depth);
                // The successor of a number is the number one more.
                let term = match written.form(predecessor) {
                    Form::Number {
                        negative: false,
                        magnitude,
                        ..
                    } => written.number(natural, false, &magnitude_more(magnitude)),
                    _ => written.offset(natural, &[1], predecessor),
                };
                self.solved(SolutionNode::Rebuilt(term, depth))
            }
            HeadOfSolution::Chain { chain, depth } => {
                let terms: Vec<Term> = parts.iter().map(|&part| term_of(part, depth)).collect();
                self.solved(SolutionNode::Rebuilt(self.chain_with(chain, &terms), depth))
            }
            HeadOfSolution::Node { node, depth } => {
                let (parts, kind) = match self.kind_part(node) {
                    Some(_) => {
                        let (kind, parts) = parts
                            .split_last()
                            .expect("a function type's kind is a part");
                        let kind = match self.solution(*kind) {
                            SolutionNode::Kind(kind) => Kinded::Is(kind),
                            SolutionNode::KindAt(site) => Kinded::Waits(site.hole()),
                            SolutionNode::Hole(hole) => Kinded::Waits(hole),
                            _ => panic!("a kind part is a kind, a site or a hole"),
                        };
                        (parts, Some(kind))
                    }
                    None => (parts, None),
                };
                let mut unders = Vec::with_capacity(parts.len());
                written
                    .form(node)
                    .parts(|branch| written.branch_form(branch), &mut |_, under| {
                        unders.push(under);
                    });
                let terms: Vec<Term> = parts
                    .iter()
                    .zip(unders)
                    .map(|(&part, under)| term_of(part, depth + under))
                    .collect();
                let mut term = written
                    .with_parts(node, &terms)
                    .expect("a head is written over as many parts as it has");
                if let Some(kind) = kind {
                    term = self.with_kind(term, kind);
                }
                self.solved(SolutionNode::Rebuilt(term, depth))
            }
        }
    }

    /// The term a solution writes `depth` deep, where it is one: a hole its
    /// mention there, each variable in place. O(`depth`) for a hole.
    pub fn solution_term_at(&self, solved: Solved, depth: u32) -> Option<Term> {
        match self.solution(solved) {
            SolutionNode::Hole(hole) => {
                let in_place: Vec<u32> = (0..depth).rev().collect();
                self.growing().unknown(depth, hole, &in_place).ok()
            }
            _ => self.solution_term(solved),
        }
    }

    /// The term a solution writes, where it is one.
    pub fn solution_term(&self, solved: Solved) -> Option<Term> {
        match self.solution_written(solved) {
            SolutionNode::Scoped(term, _)
            | SolutionNode::Rebuilt(term, _)
            | SolutionNode::Bound(term, _) => Some(term),
            SolutionNode::Hole(_)
            | SolutionNode::Whole(_)
            | SolutionNode::Kind(_)
            | SolutionNode::KindAt(_)
            | SolutionNode::Said(_) => None,
        }
    }

    /// The solution that holds the names `named` of a type's binders, or
    /// none where the type is written nowhere (`SolutionNode::Said`).
    pub fn names_said(&self, named: Option<&[NamedBinder]>) -> Solved {
        let names = named.map(|named| BinderNames(self.binder_names.intern(named.into())));
        self.solved(SolutionNode::Said(Said::Names(names)))
    }

    /// The solution that holds the term `term`, as deep as `depth`, where
    /// a type is written (`SolutionNode::Said`).
    pub fn written_said(&self, term: Term, depth: u32) -> Solved {
        self.solved(SolutionNode::Said(Said::Written(term, depth)))
    }

    /// The names `solved` holds, where it holds names: none within where
    /// they are written nowhere.
    pub fn said_names(&self, solved: Solved) -> Option<Option<&[NamedBinder]>> {
        match self.solution(solved) {
            SolutionNode::Said(Said::Names(names)) => {
                Some(names.map(|BinderNames(handle)| &**self.binder_names.get(handle)))
            }
            _ => None,
        }
    }

    /// The term and how deep it is written `solved` holds, where it holds
    /// where a type is written.
    pub fn said_written(&self, solved: Solved) -> Option<(Term, u32)> {
        match self.solution(solved) {
            SolutionNode::Said(Said::Written(term, depth)) => Some((term, depth)),
            _ => None,
        }
    }

    /// The case of `solved` as it is written: of a value compared whole,
    /// the value it holds.
    pub fn solution_written(&self, solved: Solved) -> SolutionNode {
        match self.solution(solved) {
            SolutionNode::Whole(held) => self.solution(held),
            written => written,
        }
    }

    /// How deep a solution goes: a hole none, a kind one, a term its depth
    /// kept with its node (`GrowingTerms::depth`), where a number counts
    /// its magnitude. So each part of a head lies below it: a node below
    /// it, a hole, or the number one less. O(1).
    pub fn solution_depth(&self, solved: Solved) -> u32 {
        match self.solution_term(solved) {
            Some(term) => self.growing().depth(term),
            None => match self.solution(solved) {
                SolutionNode::Kind(_) | SolutionNode::KindAt(_) => 1,
                _ => 0,
            },
        }
    }

    /// The scope of the part `index` of the imitation at `head` of a hole
    /// of `scope`, the parts before it `before`: `scope`, under each
    /// binder of the head's node above the part, bound at the type the
    /// part of that binder's type is, the mention of its hole. No
    /// evaluation: a binder's type is a hole the imitation made. O(the
    /// binders above the part).
    pub fn part_scope(&self, scope: Scope, head: SolvedHead, index: u32, before: &[Hole]) -> Scope {
        let HeadOfSolution::Node { node, .. } = *self.heads.get(head.1) else {
            return scope;
        };
        let written = self.growing();
        let (Form::FunctionType { binders, .. }
        | Form::Function { binders, .. }
        | Form::TupleType { binders }) = written.form(node)
        else {
            return scope;
        };
        // The index among the parts of each binder's type, and how many
        // binders stand above the part.
        let mut types = Vec::with_capacity(binders.len());
        let mut under = 0;
        let mut at = 0;
        written.form(node).parts_as(
            |branch| written.branch_form(branch),
            &mut |_, around, role| {
                if at == index {
                    under = around;
                }
                if matches!(role, luminus_terms::Role::Type)
                    && types.len() == around as usize
                    && around < binders.len() as u32
                {
                    types.push(at);
                }
                at += 1;
            },
        );
        let mut scope = scope;
        for binder in 0..under as usize {
            let hole = before[types[binder] as usize];
            let environment = self.scope_environment(scope);
            let depth = self.scope_depth(scope);
            let in_place: Vec<u32> = (0..depth).rev().collect();
            let type_ = self.store.value(Node::Waits {
                head: Waiting::Hole {
                    hole,
                    scope: self.mentioned_scope(environment, &in_place),
                },
                spine: Spine::NONE,
            });
            scope = self.scope_bound(scope, type_, binders.get(binder).mark);
        }
        scope
    }

    /// The values of the scope of a mention whose renaming is `renaming`,
    /// read in `environment`: what a mention evaluates its hole's scope
    /// to (`Reader::hole`).
    fn mentioned_scope(&self, environment: Environment, renaming: &[u32]) -> Environment {
        let store = &self.store;
        renaming.iter().fold(Environment::EMPTY, |scope, &index| {
            let value = store
                .lookup(environment, index)
                .expect("a mention names a variable of its scope");
            store.push(scope, value)
        })
    }

    /// What a `Binding` holds: the value, the part's index, and how many
    /// variables stand around the part.
    pub(crate) fn binding_parts(&self, binding: Binding) -> (Solved, u32, u32) {
        *self.bindings.get(binding.0)
    }

    /// The type and the mark of each binder of `term`'s node above its part
    /// `index`, outermost first: none where the part is under no binder.
    pub(crate) fn binders_above(
        &self,
        term: Term,
        index: u32,
    ) -> luminus_rules::Array<(Term, Option<luminus_terms::Class>)> {
        let written = self.growing();
        let (Form::FunctionType { binders, .. }
        | Form::Function { binders, .. }
        | Form::TupleType { binders }) = written.form(term)
        else {
            return luminus_rules::Array::new();
        };
        let mut under = 0;
        let mut at = 0;
        self.head_parts(term, &mut |_, around| {
            if at == index {
                under = around;
            }
            at += 1;
        });
        luminus_rules::Array::of(
            (0..under as usize).map(|binder| {
                let binder = binders.get(binder);
                (binder.type_, binder.mark)
            }),
            self,
        )
    }

    /// The handle of `head`.
    fn solved_head(&self, head: HeadOfSolution) -> SolvedHead {
        SolvedHead(GrownTerms, self.heads.intern(head))
    }

    /// The hole `term` mentions with each variable of a scope `depth` deep
    /// in place: a part that is that hole.
    fn mentioned_in_place(&self, term: Term, depth: u32) -> Option<Hole> {
        let Form::Unknown { unknown, renaming } = self.growing().form(term) else {
            return None;
        };
        let in_place = renaming.len() == depth
            && renaming
                .iter()
                .enumerate()
                .all(|(level, index)| index == depth - 1 - level as u32);
        in_place.then_some(unknown)
    }

    /// The arguments of the chain of applications and projections `term`
    /// is, the innermost first. O(the chain and its arguments).
    fn chain_arguments(&self, term: Term) -> Vec<Term> {
        let written = self.growing();
        let mut applied = Vec::new();
        let mut at = term;
        loop {
            match written.form(at) {
                Form::Application {
                    function,
                    arguments,
                } => {
                    applied.push(arguments);
                    at = function;
                }
                Form::Projection { value, .. } => at = value,
                _ => break,
            }
        }
        applied
            .into_iter()
            .rev()
            .flat_map(|arguments| arguments.iter())
            .collect()
    }

    /// Which arguments of the chain `term`, the innermost first
    /// (`chain_arguments`), stand at a binder of a type compared whole: of
    /// a member another block declares, read off its declared type at
    /// once (`chain_typed`), a binder written `proposition`, or whose type
    /// is a proposition, has one value or has eta
    /// (`written_compared_whole`). Two such arguments convert where their
    /// heads differ, so such an argument is compared by the equation
    /// alone, never by a head. O(the chain and the binders of the type).
    fn whole_arguments(&self, term: Term) -> Vec<bool> {
        let declared = self.member_type_at_once(self.chain_base(term));
        self.chain_typed(term, declared)
            .binders
            .into_iter()
            .map(|binder| {
                binder.is_some_and(|(source, binder)| {
                    binder.mark == Some(luminus_terms::Class::Proposition)
                        || self.written_compared_whole((source, binder.type_))
                })
            })
            .collect()
    }

    /// The declared type of the member a term of the store that grows
    /// mentions, with the store its terms are of, read at once: none for
    /// a member of the block in work and for any other term.
    fn member_type_at_once(&self, term: Term) -> Option<(Source, Term)> {
        let Form::Mention(Target::Imported(import), _) = self.growing().form(term) else {
            return None;
        };
        let (block, member) = self.source(Source::Written).imported(import);
        let global = crate::values::Global {
            source: self.store.source(block),
            member,
        };
        self.declaration_at_once(global)
            .map(|(declaration, source)| (source, declaration.type_()))
    }

    /// The chain `term` walked through `type_`, the type of what it is
    /// down to, at once: for each argument, the innermost first, the
    /// binder it stands at with the store its terms are of, and the type
    /// of the whole chain. Past a projection, or an application of another
    /// number of arguments than the function type it applies has binders,
    /// none is read. O(the chain and the binders of the type).
    fn chain_typed(&self, term: Term, type_: Option<(Source, Term)>) -> ChainTyped {
        let written = self.growing();
        // Each elimination, the innermost first: an application of so
        // many arguments, or a projection.
        let mut eliminations = Vec::new();
        let mut at = term;
        loop {
            match written.form(at) {
                Form::Application {
                    function,
                    arguments,
                } => {
                    eliminations.push(Some(arguments.len()));
                    at = function;
                }
                Form::Projection { value, .. } => {
                    eliminations.push(None);
                    at = value;
                }
                _ => break,
            }
        }
        let mut type_ = type_;
        let mut binders = Vec::new();
        for elimination in eliminations.into_iter().rev() {
            let Some(count) = elimination else {
                type_ = None;
                continue;
            };
            let applied = type_.and_then(|(source, at)| match self.source(source).form(at) {
                Form::FunctionType {
                    binders, result, ..
                } if binders.len() == count => Some((source, binders, result)),
                _ => None,
            });
            match applied {
                Some((source, applied, result)) => {
                    binders.extend((0..count).map(|index| Some((source, applied.get(index)))));
                    type_ = Some((source, result));
                }
                None => {
                    binders.extend(std::iter::repeat_n(None, count));
                    type_ = None;
                }
            }
        }
        ChainTyped { binders, type_ }
    }

    /// Whether the chain `term`, down to what has the type `type_`, is of
    /// a type compared whole (`written_compared_whole`), read at once.
    fn chain_compared_whole(&self, term: Term, type_: (Source, Term)) -> bool {
        self.chain_typed(term, Some(type_))
            .type_
            .is_some_and(|type_| self.written_compared_whole(type_))
    }

    /// Whether the chain `term` down to the member `target` names is of a
    /// type compared whole (`written_compared_whole`), read at once. A
    /// constructor applied is too: eta compares any value of its type with
    /// it, so it is no head beside them.
    fn member_chain_compared_whole(&self, term: Term) -> bool {
        self.member_type_at_once(self.chain_base(term))
            .is_some_and(|type_| self.chain_compared_whole(term, type_))
    }

    /// The chain `term` is with its arguments, the innermost first,
    /// `arguments` (`chain_arguments`): its eliminations read down, then
    /// written again from its head up. O(the chain and its arguments).
    fn chain_with(&self, term: Term, arguments: &[Term]) -> Term {
        let written = self.growing();
        let mut eliminations = Vec::new();
        let mut at = term;
        loop {
            match written.form(at) {
                Form::Application {
                    function,
                    arguments,
                } => {
                    eliminations.push(Ok(arguments.len()));
                    at = function;
                }
                Form::Projection { value, field } => {
                    eliminations.push(Err(field));
                    at = value;
                }
                _ => break,
            }
        }
        let mut next = 0;
        for elimination in eliminations.into_iter().rev() {
            at = match elimination {
                Ok(count) => {
                    let applied = written.application(at, &arguments[next..next + count]);
                    next += count;
                    applied
                }
                Err(field) => written.projection(at, field),
            };
        }
        at
    }

    /// What a term of the store that grows is to the holes, by its node as
    /// written: down a chain of applications and projections to what
    /// stands at its head (`solution_shape`). O(the chain).
    fn term_shape(&self, term: Term, (depth, root): (u32, Option<Scope>)) -> TermShape {
        let written = self.growing();
        match written.form(term) {
            Form::Number {
                type_,
                negative: false,
                magnitude,
            } => {
                if let Some(natural) = self.natural_named(type_) {
                    return match magnitude {
                        [] => TermShape::Zero(natural),
                        _ => {
                            let less = magnitude_less(magnitude);
                            let natural_type = written.mention_at(natural, None);
                            TermShape::Number(natural, written.number(natural_type, false, &less))
                        }
                    };
                }
                return TermShape::Node;
            }
            Form::Offset { type_, by, rest } => {
                let Some(natural) = self.natural_named(type_) else {
                    return TermShape::Node;
                };
                let less = magnitude_less(by);
                let predecessor = match less.is_empty() {
                    true => rest,
                    false => written.offset(type_, &less, rest),
                };
                return TermShape::Successor(natural, predecessor);
            }
            _ => {}
        }
        // Down the chain of eliminations to its head: the arguments of an
        // application of the head itself are those of a constructor.
        let mut at = term;
        let mut eliminations = 0;
        let mut applied = None;
        loop {
            match written.form(at) {
                Form::Unknown { .. } => return TermShape::Waits,
                Form::Variable(index) => {
                    return match self.variable_shape(index, (depth, root)) {
                        TermShape::Node if eliminations > 0 => TermShape::Chain,
                        shape => shape,
                    };
                }
                Form::Mention(target, _) => {
                    if self.gives_proof_at_once(target) {
                        return TermShape::Other;
                    }
                    if let Some((natural, number)) = self.natural_constructor(target) {
                        let one = applied.filter(|arguments: &luminus_terms::Terms<'_>| {
                            eliminations == 1 && arguments.len() == 1
                        });
                        match (
                            number,
                            eliminations,
                            one.and_then(|arguments| arguments.iter().next()),
                        ) {
                            (0, 0, _) => return TermShape::Zero(natural),
                            (1, _, Some(predecessor)) => {
                                return TermShape::Successor(natural, predecessor);
                            }
                            _ => {}
                        }
                    }
                    // A member mentioned alone opens as a call of it does;
                    // one whose call is computed is computed only at its
                    // arguments, and alone is a head.
                    let call = self.call_of(target);
                    return match (call, eliminations) {
                        (CallOfMember::Stays | CallOfMember::Computed, _)
                            if self.member_chain_compared_whole(term) =>
                        {
                            TermShape::Other
                        }
                        (CallOfMember::Stays | CallOfMember::Computed, 0) => TermShape::Node,
                        (CallOfMember::Stays, _)
                            if self.known_at(target) == Some(KnownAt::Equal) =>
                        {
                            TermShape::Other
                        }
                        (CallOfMember::Stays, _) => TermShape::Chain,
                        _ if written.mentions_unknown(term) => TermShape::Waits,
                        _ => TermShape::Other,
                    };
                }
                Form::Application {
                    function,
                    arguments,
                } => {
                    eliminations += 1;
                    applied = Some(arguments);
                    at = function;
                }
                Form::Projection { value, .. } => {
                    eliminations += 1;
                    applied = None;
                    at = value;
                }
                // A tuple is compared with any value of its type by eta.
                Form::Tuple { .. } if eliminations == 0 => return TermShape::Other,
                Form::Sort(..)
                | Form::FunctionType { .. }
                | Form::TupleType { .. }
                | Form::Number { .. }
                | Form::Offset { .. }
                | Form::List { .. }
                    if eliminations == 0 =>
                {
                    return TermShape::Node;
                }
                _ if written.mentions_unknown(term) => return TermShape::Waits,
                _ => return TermShape::Other,
            }
        }
    }

    /// What conversion does with a call of the member `target` names, a
    /// term of the store that grows names (`CallOfMember`). Read off the
    /// declaration at once; a member of the block in work, whose
    /// definition is the elaborator's to find, opens.
    fn call_of(&self, target: luminus_terms::Target) -> CallOfMember {
        let luminus_terms::Target::Imported(import) = target else {
            return CallOfMember::Opens;
        };
        let (block, member) = self.source(Source::Written).imported(import);
        let global = crate::values::Global {
            source: self.store.source(block),
            member,
        };
        let Some((declaration, source)) = self.declaration_at_once(global) else {
            return CallOfMember::Opens;
        };
        if !self.rules_on(global).is_empty() {
            return CallOfMember::Opens;
        }
        match declaration {
            Declaration::Definition { .. } => CallOfMember::Opens,
            Declaration::External { type_, .. } if !self.gives_sort(source, type_) => {
                CallOfMember::Computed
            }
            Declaration::External { .. }
            | Declaration::Former { .. }
            | Declaration::Constructor { .. }
            | Declaration::Declared { .. } => CallOfMember::Stays,
        }
    }

    /// Whether `type_`, written in `source`, is a sort past the binders
    /// of its function types: the type of a former.
    fn gives_sort(&self, source: Source, type_: Term) -> bool {
        let terms = self.source(source);
        let mut at = type_;
        loop {
            match terms.form(at) {
                Form::FunctionType { result, .. } => at = result,
                Form::Sort(..) => return true,
                _ => return false,
            }
        }
    }

    /// The member another block declares that `target` names, a term of
    /// the store that grows names: none for a member of the block in work,
    /// whose declaration is the elaborator's to find.
    fn declared_at_once(&self, target: Target) -> Option<(crate::values::Global, Declaration)> {
        let Target::Imported(import) = target else {
            return None;
        };
        let (block, member) = self.source(Source::Written).imported(import);
        let global = crate::values::Global {
            source: self.store.source(block),
            member,
        };
        self.declaration_at_once(global)
            .map(|(declaration, _)| (global, declaration))
    }

    /// The `Natural` a term names, as the type of a number: a mention of
    /// the `type` its block states to be the `Natural`.
    fn natural_named(&self, type_: Term) -> Option<Target> {
        let Form::Mention(target, _) = self.growing().form(type_) else {
            return None;
        };
        let (global, _) = self.declared_at_once(target)?;
        (self.source(global.source).known(global.member) == Some(Known::Natural)).then_some(target)
    }

    /// The `Natural` whose constructor `target` names, with the
    /// constructor's number: zero, or the successor.
    fn natural_constructor(&self, target: Target) -> Option<(Target, u32)> {
        let (global, Declaration::Constructor { former, number, .. }) =
            self.declared_at_once(target)?
        else {
            return None;
        };
        let block = self.source(global.source);
        if block.known(former) != Some(Known::Natural) {
            return None;
        }
        let Target::Imported(import) = target else {
            return None;
        };
        let (held, _) = self.source(Source::Written).imported(import);
        let natural = self.growing().import(held, former);
        Some((Target::Imported(natural), number))
    }

    /// Whether `term`, written at a scope, reads nothing of it: no
    /// variable it does not bind, no hole, whose mention reads the scope,
    /// and no member of the block in work, which the scope's clock unfolds
    /// or not. Such a term reads alike at every scope of its member.
    /// O(the nodes of the term).
    pub(crate) fn reads_no_scope(&self, term: Term) -> bool {
        let written = self.growing();
        let mut pending = vec![(term, 0)];
        while let Some((at, around)) = pending.pop() {
            let form = written.form(at);
            match form {
                Form::Variable(index) if index >= around => return false,
                Form::Unknown { .. } | Form::Mention(Target::Own(_), _) => return false,
                _ => {}
            }
            form.parts(|branch| written.branch_form(branch), &mut |part, under| {
                pending.push((part, around + under));
            });
        }
        true
    }

    /// What its block states of the member `target` names, as far as the
    /// holes read it.
    fn known_at(&self, target: Target) -> Option<KnownAt> {
        let (global, _) = self.declared_at_once(target)?;
        match self.source(global.source).known(global.member) {
            Some(Known::Equal { .. }) => Some(KnownAt::Equal),
            _ => None,
        }
    }
}

/// What conversion does with a call of a member (`World::call_of`), and
/// so what the call is to the holes. A head is a value conversion keeps
/// as written: one of its key is one with another exactly where their
/// parts are, and one of another key never (`Shape::Head`). Only a call
/// that stays is so. A call conversion computes or opens stands for what
/// it comes to, which may be a value of any head, or one value at other
/// arguments, so a key would tell it apart from values it converts with:
/// it is compared by the language's equation alone, and waits where it
/// mentions a hole (`language/theory.md`, Conversion and equality:
/// computation reduces the externals of Constants and keys, and a
/// declared former is injective).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CallOfMember {
    /// A definition, held shut or not (`#[unfolds_only_when_closed]`
    /// opens where its arguments are closed, and where conversion compares
    /// it), a member a rule of computation in force reads, and a member of
    /// the block in work: conversion opens a call of it.
    Opens,
    /// An `external` that gives no sort, a function: conversion computes
    /// a call of it where its result names its value (`declared.rs`,
    /// `declared_value`; `number_values.rs`, `computed`), as `natural` of
    /// a literal word is that number. Mentioned alone it is a head.
    Computed,
    /// A `type`, a constructor, a declared former (an `external` that
    /// gives a sort) and a definition whose body is not written: conversion
    /// compares two calls of it by their arguments alone.
    Stays,
}

/// What a term is to the holes (`World::term_shape`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TermShape {
    /// A head over the parts of its node, which no elimination is.
    Node,
    /// A chain of eliminations down to a rigid head: a head over its
    /// arguments.
    Chain,
    /// The `Natural`'s zero.
    Zero(Target),
    /// The successor of the term, of the `Natural`.
    Successor(Target, Term),
    /// A number of the `Natural` above zero, written in digits: the
    /// successor of the number one less, written at the `Natural`'s
    /// mention with no level, made where it is read (`Shape::Leaf`).
    Number(Target, Term),
    Waits,
    Other,
}

/// What `World::written_compared_whole` asks of a type it reads: that its
/// values that are no constructor's convert with values of other heads, by
/// eta or by one value; or that it has one value, as a field of a type of
/// one value and the result of a function type must.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Whole {
    Eta,
    OneValue,
}

/// A chain of applications and projections walked through the type of
/// what it is down to (`World::chain_typed`): the binder each argument
/// stands at, the innermost first, with the store its terms are of, and
/// the type of the whole chain, where they are read.
struct ChainTyped {
    binders: Vec<Option<(Source, Binder)>>,
    type_: Option<(Source, Term)>,
}

/// What a member is to the holes (`World::known_at`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum KnownAt {
    /// The former the library states to be `Equal`.
    Equal,
}

/// Where a value of a class stands (`World::solution_shape`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Standing {
    Scope(Scope),
    Depth(u32),
    Binding(Binding),
}

/// One less than a magnitude above zero, the words of 32 bits lowest
/// first, with no zero word at its high end.
/// The digits of a magnitude one more, in words of 32 bits, the lowest
/// first.
fn magnitude_more(magnitude: &[u32]) -> Vec<u32> {
    let mut more = magnitude.to_vec();
    for word in &mut more {
        let (value, carried) = word.overflowing_add(1);
        *word = value;
        if !carried {
            return more;
        }
    }
    more.push(1);
    more
}

fn magnitude_less(magnitude: &[u32]) -> Vec<u32> {
    let mut less = magnitude.to_vec();
    for word in &mut less {
        let (value, borrowed) = word.overflowing_sub(1);
        *word = value;
        if !borrowed {
            break;
        }
    }
    while less.last() == Some(&0) {
        less.pop();
    }
    less
}

/// What a comparison does where it meets a hole whose head it has not
/// read.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Holes {
    /// It needs the two sides to be one, which the rule that compared
    /// requires as `Unify`.
    Require,
    /// It reads the hole's head, and waits until the hole is told: the
    /// mode of a comparison that tests, and tells nothing.
    Wait,
}

impl<'w, 'b> Reader<'w, 'b> {
    /// The value of a mention of the hole `cell` with `renaming`, in
    /// `environment`.
    pub(crate) fn hole(
        self,
        cell: Hole,
        renaming: Renaming<'_>,
        environment: Environment,
    ) -> Result<Value, Wrong> {
        let store = self.store();
        // The values of the variables out to the outermost one named,
        // innermost first.
        let reach = renaming.iter().max().map_or(0, |index| index + 1);
        let mut around = Vec::with_capacity(reach as usize);
        let mut at = environment;
        for _ in 0..reach {
            let value = store.lookup(at, 0).ok_or(Wrong::Malformed)?;
            around.push(value);
            at = store.outside(at, 1).ok_or(Wrong::Malformed)?;
        }
        let scope = renaming.iter().fold(Environment::EMPTY, |scope, index| {
            store.push(scope, around[index as usize])
        });
        Ok(store.value(Node::Waits {
            head: Waiting::Hole { hole: cell, scope },
            spine: Spine::NONE,
        }))
    }

    /// The form of `term`, of `source`, where a hole is read as the term
    /// it stands for, once it is told: what a rule that reads the form of
    /// a part, as a call reads whether its function is a mention, reads
    /// where the part is a hole. The parts of a form read through stand
    /// under the hole's scope, which is where the part stands only where
    /// the hole is mentioned in place.
    #[waits]
    pub(crate) fn form_through(self, source: Source, term: Term) -> Result<Form<'w, Hole>, Wrong> {
        let Form::Unknown { unknown, .. } = self.world.source(source).form(term) else {
            return Ok(self.world.source(source).form(term));
        };
        let Some(told) = self
            .world
            .solution_term(self.reply::<Solved>(Wanted::Hole(unknown)).await?)
        else {
            return Err(Wrong::Malformed);
        };
        Ok(self.world.source(Source::Written).form(told))
    }

    /// Where `value` is written, as it stands, under no elimination and
    /// with the values of its scope each the variable in place: at a hole
    /// a rule decided, or as a function type or a tuple type of a term of
    /// the store that grows, that term; with how deep the scope is
    /// (`luminus_elaboration`, `written_here`). None for any other value.
    /// O(the scope).
    pub fn written_at(self, value: Value) -> Option<(WrittenAt, u32)> {
        let store = self.store();
        let in_place = |values: Environment| {
            store
                .environment_values(values)
                .iter()
                .enumerate()
                .all(|(level, &value)| store.level_as_it_stands(value) == Some(level as u32))
        };
        let (written, values) = match store.node_as_it_stands(value) {
            Node::Waits {
                head: Waiting::Hole { hole, scope },
                spine: Spine::NONE,
            } if hole.decided().is_some() => (WrittenAt::Hole(hole), scope),
            Node::FunctionType { closure, .. } | Node::TupleType(closure)
                if matches!(closure.source, Source::Written) =>
            {
                (WrittenAt::Term(closure.term), closure.environment)
            }
            _ => return None,
        };
        in_place(values).then(|| (written, store.length(values)))
    }

    /// `value`, whose head as it stands is a hole, with that hole read as
    /// the term `written` (`luminus_elaboration`, `written_type`), written
    /// under the outermost `depth` variables of the hole's scope, read at
    /// the values its mention gives them, under the eliminations applied
    /// to it. None where no hole stands at its head, or its scope is not
    /// so deep. O(the term read, and the scope).
    #[waits]
    pub fn read_as_written(
        self,
        value: Value,
        (written, depth): (Term, u32),
    ) -> Result<Option<Value>, Wrong> {
        let store = self.store();
        let Node::Waits {
            head: Waiting::Hole { scope, .. },
            spine,
        } = store.node_as_it_stands(value)
        else {
            return Ok(None);
        };
        let Some(outer) = store.environment_outer(scope, depth) else {
            return Ok(None);
        };
        let read = self
            .evaluate(Source::Written, Instance::OWN, outer, written)
            .await?;
        self.eliminated(read, spine).await.map(Some)
    }

    /// The value that waits on the hole `cell`, with the values `scope`
    /// of its scope and the eliminations `spine`, opened: the term the
    /// hole stands for read under them, once the hole is told.
    #[waits]
    pub fn hole_opened(self, cell: Hole, scope: Environment, spine: Spine) -> Result<Value, Wrong> {
        let Some(term) = self
            .world
            .solution_term(self.reply::<Solved>(Wanted::Hole(cell)).await?)
        else {
            return Err(Wrong::Malformed);
        };
        let value = self
            .evaluate(Source::Written, Instance::OWN, scope, term)
            .await?;
        self.eliminated(value, spine).await
    }

    /// The kind `kind` stands for: at a site of the block, as the block
    /// whole decides it (`KindAt`).
    #[waits]
    pub fn kind(self, kind: FunctionKind) -> Result<Kind, Wrong> {
        let site = match kind {
            FunctionKind::Is(kind) => return Ok(kind),
            FunctionKind::Site(site) => site,
        };
        // The site's kind reads the classes of its function type, which a
        // hole not told yet leaves open: the reader waits on each such
        // hole where it stands, so an attempt that never tells one is
        // stuck on its own hole, not on the question.
        let (_, term) = self
            .world
            .kind_sites
            .get(&site)
            .expect("a kind site is kept where it is made");
        self.holes_told(term).await?;
        let found: crate::FoundKind = self.reply(Wanted::Kind(site)).await?;
        Ok(found.0)
    }

    /// Waits until each hole `term` reaches is told: its own, and those
    /// their solutions mention. O(the holes reached).
    #[waits]
    pub(crate) fn holes_told(self, term: Term) -> Result<(), Wrong> {
        let world = self.world;
        let written = world.growing();
        let mut pending = luminus_rules::Array::of(written.unknowns(term), world);
        let mut seen: luminus_structures::Dictionary<Hole, ()> =
            luminus_structures::Dictionary::new();
        let mut next = 0;
        while next < pending.len() {
            let cell = pending.read(world)[next];
            next += 1;
            if cell.named().is_some() || seen.get(&cell, world).is_some() {
                continue;
            }
            seen = seen.insert(cell, (), world);
            let imitation = self.reply::<Solved>(Wanted::Hole(cell)).await?;
            if let Some(inner) = world.solution_term(imitation) {
                pending = pending.extended(written.unknowns(inner), world);
            }
        }
        Ok(())
    }

    /// The function type or the function of `closure`, whose kind waits
    /// on the hole `cell`, with the eliminations `spine`, opened: of the
    /// kind the hole stands for, once it is told.
    #[waits]
    pub fn kind_opened(self, cell: Hole, closure: Closure, spine: Spine) -> Result<Value, Wrong> {
        let kind = match self
            .world
            .solution(self.reply::<Solved>(Wanted::Hole(cell)).await?)
        {
            SolutionNode::Kind(kind) => FunctionKind::Is(kind),
            SolutionNode::KindAt(site) => FunctionKind::Site(site),
            _ => return Err(Wrong::Malformed),
        };
        let node = match self.world.source(closure.source).form(closure.term) {
            Form::FunctionType { .. } => Node::FunctionType { kind, closure },
            Form::Function { .. } => Node::Function { kind, closure },
            _ => return Err(Wrong::Malformed),
        };
        let value = self.store().value(node);
        self.eliminated(value, spine).await
    }
}

impl World<'_> {
    /// The variables `value` names, by level, read as it stands: nothing is
    /// computed, so what a value names is what was written into it. A
    /// hole names what its solution names, read in its scope once it is
    /// told, and each hole that solution reaches is waited on: a hole
    /// stands for what it is told, not for every variable it could be
    /// told. Rounds: the values written are walked, each read once, and
    /// each hole met is then read through, its solution walked in the
    /// next round. O(the values reached and the holes they reach).
    #[luminus_rules::waits]
    pub fn named<'w>(&'w self, value: Value) -> Result<Vec<u32>, Wrong> {
        let world = self;
        let region = luminus_rules::region().await;
        let mut levels: luminus_rules::Array<u32> = luminus_rules::Array::new();
        let mut holes: luminus_rules::Array<(luminus_rules::Hole, Environment)> =
            luminus_rules::Array::new();
        let mut round: luminus_rules::Array<Value> = luminus_rules::Array::of([value], world);
        let mut next = 0;
        loop {
            let (found, met) = world.named_as_written(round.read(world))?;
            levels = levels.extended(found, world);
            for (cell, scope) in met {
                if !holes.read(world).iter().any(|&(held, _)| held == cell) {
                    holes = holes.with((cell, scope), world);
                }
            }
            let Some(&(cell, scope)) = holes.read(world).get(next) else {
                break;
            };
            next += 1;
            let imitation: crate::holes::Solved = crate::waiting::read_as(
                world
                    .reply(region, crate::waiting::Wanted::Hole(cell))
                    .await?,
            );
            let Some(term) = world.solution_term(imitation) else {
                return Err(Wrong::Malformed);
            };
            // What the solution mentions of the scope, and each hole it
            // reaches, told before it is read.
            let reader = world.reader_in(region, Clock::FINISHED, Context::EMPTY);
            reader.holes_told(term).await?;
            let closure = Closure {
                source: crate::values::Source::Written,
                instance: crate::values::Instance::OWN,
                term,
                environment: scope,
            };
            round = luminus_rules::Array::of(world.closure_named(closure, 0)?, world);
        }
        let mut named: Vec<u32> = levels.read(world).to_vec();
        named.sort_unstable();
        named.dedup();
        Ok(named)
    }

    /// The values of `closure`'s environment its term may read, the `before`
    /// variables it binds first counted.
    fn closure_named(&self, closure: Closure, before: u32) -> Result<Vec<Value>, Wrong> {
        let range = self.source(closure.source).free_range(closure.term) + before;
        (0..range)
            .map(|index| {
                self.store
                    .lookup(closure.environment, index)
                    .ok_or(Wrong::Malformed)
            })
            .collect()
    }

    /// The variables `values` name as they are written, and the holes they
    /// meet, each with its scope: a loop over a stack of the values still
    /// to read, each read once.
    #[allow(clippy::type_complexity)]
    fn named_as_written(
        &self,
        values: &[Value],
    ) -> Result<(Vec<u32>, Vec<(luminus_rules::Hole, Environment)>), Wrong> {
        let world = self;
        let store = &world.store;
        let mut levels = Vec::new();
        let mut holes = Vec::new();
        let mut seen: Set<Identified<Value>> = Set::default();
        let mut stack = values.to_vec();
        let in_closure =
            |closure: Closure, before: u32, stack: &mut Vec<Value>| -> Result<(), Wrong> {
                let range = world.source(closure.source).free_range(closure.term) + before;
                for index in 0..range {
                    stack.push(
                        store
                            .lookup(closure.environment, index)
                            .ok_or(Wrong::Malformed)?,
                    );
                }
                Ok(())
            };
        while let Some(value) = stack.pop() {
            if !seen.insert(Identified(value)) {
                continue;
            }
            match store.node_as_it_stands(value) {
                Node::FunctionType { closure, .. }
                | Node::Function { closure, .. }
                | Node::TupleType(closure) => in_closure(closure, 0, &mut stack)?,
                Node::Tuple(values)
                | Node::Rigid {
                    arguments: values, ..
                } => stack.extend_from_slice(store.list(values)),
                Node::Offset { rest, .. } => stack.push(rest),
                Node::Allocated { call, .. } => stack.push(call),
                Node::Waits { head, spine } => {
                    match head {
                        Waiting::Head(Head::Variable(level)) => levels.push(level),
                        Waiting::Head(Head::Global(..)) => {}
                        Waiting::Head(Head::Join(statement)) => {
                            let statement = store.statement_closure(statement);
                            in_closure(statement.closure, statement.before, &mut stack)?;
                        }
                        Waiting::Head(Head::Cast(cast)) => {
                            stack.extend([cast.from, cast.to, cast.value])
                        }
                        Waiting::Head(
                            Head::Repeated(closure) | Head::Moved(closure) | Head::Decided(closure),
                        )
                        | Waiting::KindHole { closure, .. } => {
                            in_closure(closure, 0, &mut stack)?;
                        }
                        // A hole is read through in the next round.
                        Waiting::Hole { hole, scope } => holes.push((hole, scope)),
                    }
                    for elimination in store.eliminations(spine) {
                        match elimination {
                            Elimination::Apply(values) => {
                                stack.extend_from_slice(store.list(values))
                            }
                            Elimination::Project(_) | Elimination::Field { .. } => {}
                            Elimination::Match(closure) => in_closure(closure, 0, &mut stack)?,
                            Elimination::Take(statement) => {
                                let statement = store.statement_closure(statement);
                                in_closure(statement.closure, statement.before, &mut stack)?;
                            }
                        }
                    }
                }
                // A sort, a proof, a number and a function no term writes
                // name nothing that is chosen.
                Node::Sort { .. }
                | Node::Proof { .. }
                | Node::Ap { .. }
                | Node::Family(_)
                | Node::Natural { .. }
                | Node::Word { .. } => {}
            }
        }
        Ok((levels, holes))
    }
}

impl World<'_> {
    /// Whether `value` mentions a hole: kept with it in the store. O(1).
    pub(crate) fn mentions_hole(&self, value: Value) -> bool {
        self.store.mentions_hole(value)
    }
}

#[cfg(test)]
mod tests {
    //! Terms with holes the test makes and tells, read by the checker:
    //! each test is an action the try of a block question posts, which
    //! tells the block what it found (`Said`).

    use luminus_machine::{Ending, Machine};
    use luminus_rules::{
        Acting, Action, ContentOrder, Datum, Fact, Feature, Hole, PlacedNowhere, Question, Refusal,
        Rules, Single, ask, final_value, head, hole, owned, posed, post, region, require, tell,
        tells, waits,
    };
    use luminus_structures::Identity as _;
    use luminus_terms::{Binder, Class, Default, Form, Kind, Kinded, Term, TermBuilder};

    use super::{SolutionNode, Solved};
    use crate::World;
    use crate::convert::Comparison;
    use crate::evaluate::Reader;
    use crate::features::conversion::{Conversion, Unify};
    use crate::values::FunctionKind;
    use crate::values::{Environment, Instance, Node, ReadUnder, Source, Value, Waiting};
    use crate::waiting::passed;
    use crate::world::{Asked, Clock, Context};

    fn binder(type_: Term) -> Binder {
        Binder {
            type_,
            name: None,
            mark: None,
            constant: false,
            default: Default::Written,
        }
    }

    struct Testing;
    impl Feature for Testing {}

    /// A value of the checker as a value of the engine.
    #[derive(Clone, Copy, Debug, luminus_rules::Identity, Datum)]
    struct Valued(Value);

    /// The weak head of a value.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
    struct HeadOf(Valued);

    impl Question for HeadOf {
        type Answer = Valued;
        type Owner = Testing;
        const REQUIRED: bool = true;
    }

    /// Whether two values convert, as a test that tells nothing.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere)]
    struct Converts(Valued, Valued);

    impl Question for Converts {
        type Answer = bool;
        type Owner = Testing;
        const REQUIRED: bool = true;
    }

    /// What each test does, as the try of a block: what it plays, and,
    /// where the play says so, whether the hole is told.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, PlacedNowhere, ContentOrder)]
    struct Scenario {
        play: Play,
        told: bool,
    }

    /// What a scenario plays.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
    enum Play {
        /// A value read under a binder waits on a hole, and opens to its
        /// term read under the values of its scope once it is told; or
        /// waits for good where it is not.
        Opens,
        /// A comparison required of a hole requires `Unify`, which tells
        /// it; a test after reads it told.
        Unifies,
        /// A test comparison of a hole waits until it is told; or for good
        /// where it is not.
        Waits,
        /// A term with a hole told a term, given back so that it is
        /// frozen.
        Freezes,
        /// A function type whose kind waits on a hole: a test comparison
        /// with one of a kind waits until the hole is told; or for good
        /// where it is not.
        KindWaits,
        /// The rule of a function type whose kind waits checks it and
        /// tells the hole nothing; `kind_read` says what its kind reads.
        KindRead,
    }

    impl Scenario {
        /// `play`, which reads no telling.
        fn of(play: Play) -> Scenario {
            Scenario { play, told: false }
        }

        /// `play`, the hole told or not.
        fn telling(play: Play, told: bool) -> Scenario {
            Scenario { play, told }
        }
    }

    impl Question for Scenario {
        /// The word of a term of the store that grows, or zero.
        type Answer = u32;
        type Owner = Testing;
        const BLOCK: bool = true;
    }

    /// A scenario played: it makes and fills holes, so it is an action.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
    struct Played(Scenario);

    impl Action for Played {}

    impl luminus_rules::Placed<World<'_>> for Played {
        fn place(
            self,
            _: &World<'_>,
            _: luminus_rules::Descriptions<'_>,
        ) -> Option<luminus_rules::Place> {
            None
        }
    }

    impl luminus_rules::Placed<World<'_>> for crate::Unify {
        fn place(
            self,
            _: &World<'_>,
            _: luminus_rules::Descriptions<'_>,
        ) -> Option<luminus_rules::Place> {
            None
        }
    }

    /// What a scenario's maker says of the one hole it makes: nothing
    /// more, as no test reads where it stands.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, ContentOrder)]
    pub struct TestHole;

    impl luminus_rules::Description<World<'_>> for TestHole {
        type Made = Hole;
        fn place(self, _: &World<'_>) -> Option<luminus_rules::Place> {
            None
        }
    }

    /// What the scenario played found: a block's fact, told once.
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Datum, luminus_rules::ContentOrder)]
    struct Said;

    /// Told once.
    impl Fact for Said {
        type Holds = Single<u32>;
    }

    /// The try of a scenario: it posts the scenario played, and answers
    /// what it found.
    #[waits]
    fn scenario<'w, 'b>(
        question: Scenario,
        _: luminus_rules::Acting,
        _: &'w World<'b>,
    ) -> Result<u32, Refusal> {
        post(Played(question)).await;
        let Single(found) = final_value(owned(question, Said)).await;
        Ok(found)
    }

    #[waits]
    fn played<'w, 'b>(action: Played, acting: Acting, world: &'w World<'b>) -> Result<(), Refusal> {
        let found = scenario_played(action.0, acting, world).await?;
        tells::<Said>().tell(action.0, Said, Single(found)).await;
        Ok(())
    }

    /// A reader of closed values, outside a run.
    fn reader<'w, 'b>(world: &'w World<'b>) -> Reader<'w, 'b, ()> {
        Reader::of(world, ReadUnder::closed(()))
    }

    /// The value of a closed term of the store that grows.
    #[waits]
    fn evaluated<'w, 'b>(term: Term, world: &'w World<'b>) -> Result<Value, Refusal> {
        let reader = reader(world).in_run(region().await);
        let value = reader
            .evaluate(Source::Written, Instance::OWN, Environment::EMPTY, term)
            .await;
        Ok(passed(value)?.expect("a closed term of the store evaluates"))
    }

    #[waits]
    fn head_of<'w, 'b>(question: HeadOf, world: &'w World<'b>) -> Result<Valued, Refusal> {
        let reader = reader(world).in_run(region().await);
        let HeadOf(Valued(value)) = question;
        let head = reader.weak_head(value).await;
        Ok(Valued(passed(head)?.expect("a weak head is read").value()))
    }

    #[waits]
    fn converts<'w, 'b>(question: Converts, world: &'w World<'b>) -> Result<bool, Refusal> {
        let reader = reader(world).in_run(region().await);
        let Converts(Valued(left), Valued(right)) = question;
        let same = reader.compare(0, left, right, Comparison::Same).await;
        Ok(passed(same)?.expect("a test comparison answers"))
    }

    /// A rule for `Unify` that tells nothing: the language lists each
    /// kind of action it posts, which orders it among the others of its
    /// group.
    #[waits]
    fn unify_by_nothing(_: Unify, _: Acting, _: &World<'_>) -> Result<(), Refusal> {
        Ok(())
    }

    /// The test's rule for `Unify`: a hole on either side is told the
    /// term `Type`, and a kind hole the kind of the other side.
    #[waits]
    fn unify_by_telling<'w, 'b>(
        question: Unify,
        acting: Acting,
        world: &'w World<'b>,
    ) -> Result<(), Refusal> {
        let pair = world.unified(question);
        let sort = world.store.written.sort_at(None, None);
        let (left, right) = pair.subject.pair();
        for index in luminus_rules::indices(0..2) {
            let [one, other] = [[left, right][index], [left, right][1 - index]];
            match (
                world.store.node_as_it_stands(one),
                world.store.node_as_it_stands(other),
            ) {
                (
                    Node::Waits {
                        head: Waiting::Hole { hole: cell, .. },
                        ..
                    },
                    _,
                ) => tell(acting, cell, told_term(world, sort)).await,
                (
                    Node::Waits {
                        head: Waiting::KindHole { hole: cell, .. },
                        ..
                    },
                    Node::FunctionType {
                        kind: FunctionKind::Is(kind),
                        ..
                    }
                    | Node::Function {
                        kind: FunctionKind::Is(kind),
                        ..
                    },
                ) => tell(acting, cell, world.solved(SolutionNode::Kind(kind))).await,
                _ => {}
            }
        }
        Ok(())
    }

    /// The question a comparison places its faults at: the type of the
    /// one member of the block in work.
    fn placed(world: &World<'_>) -> Asked {
        let member = luminus_terms::Member::of_index(0);
        let global = crate::values::Global {
            source: Source::Work,
            member,
        };
        let (declaration, source) = world
            .declaration_at_once(global)
            .expect("the block in work declares one member");
        Asked {
            term: declaration.type_(),
            source,
            context: Context::EMPTY,
            expected: None,
            member,
            clock: Clock::FINISHED,
            whole: None,
            node: None,
        }
    }

    /// The scope of what reads nothing of the block in work: the tests'
    /// holes are told there, and no reader of a hole reads it.
    fn closed_scope(world: &World<'_>) -> super::Scope {
        world.scope_at(placed(world))
    }

    /// `term`, told at the closed scope.
    fn told_term(world: &World<'_>, term: Term) -> Solved {
        world.solved(SolutionNode::Scoped(term, closed_scope(world)))
    }

    /// `term`, told at the scope of one variable of the type `type_`:
    /// the scope of a hole mentioned under one binder.
    fn told_under_one(world: &World<'_>, term: Term, type_: Value) -> Solved {
        let scope = world.scope_bound(closed_scope(world), type_, None);
        world.solved(SolutionNode::Scoped(term, scope))
    }

    #[waits]
    fn scenario_played<'w, 'b>(
        question: Scenario,
        acting: Acting,
        world: &'w World<'b>,
    ) -> Result<u32, Refusal> {
        let written = &world.store.written;
        let cell: Hole = hole(acting, TestHole).await;
        let sort = written.sort_at(None, None);
        let told_sort = told_term(world, sort);
        let telling = question.told;
        match question.play {
            Play::Opens => {
                // `(function (x: Type) => ?h)(Type)`, `?h` of the scope of
                // `x`, told `x`.
                let mention = written.unknown(1, cell, &[0]).expect("under its binder");
                let function = written.function(Kind::Runs, &[binder(sort)], mention);
                let applied = written.application(function, &[sort]);
                let value = evaluated(applied, world).await?;
                let Node::Waits {
                    head: Waiting::Hole { scope, .. },
                    ..
                } = world.store.node_as_it_stands(value)
                else {
                    panic!("a mention of a hole waits on it");
                };
                let type_ = evaluated(sort, world).await?;
                assert!(matches!(
                    &world.store.environment_values(scope)[..],
                    [value] if value.identical(&type_)
                ));
                require(HeadOf(Valued(value)), Valued(type_)).await;
                if telling {
                    let x = written.variable(1, 0).expect("under its binder");
                    tell(acting, cell, told_under_one(world, x, type_)).await;
                }
                Ok(0)
            }
            Play::Unifies => {
                let value =
                    evaluated(written.unknown(0, cell, &[]).expect("closed"), world).await?;
                let type_ = evaluated(sort, world).await?;
                let at = placed(world);
                require(
                    world.converts(at, (Context::EMPTY, value, type_, Comparison::Same)),
                    (),
                )
                .await;
                require(Converts(Valued(value), Valued(type_)), true).await;
                Ok(0)
            }
            Play::Waits => {
                let value =
                    evaluated(written.unknown(0, cell, &[]).expect("closed"), world).await?;
                let type_ = evaluated(sort, world).await?;
                require(Converts(Valued(value), Valued(type_)), true).await;
                if telling {
                    tell(acting, cell, told_sort).await;
                }
                Ok(0)
            }
            Play::KindWaits => {
                // `function (x: Type) -> Type`, its kind `?k`, against the
                // one that runs.
                let waits = written.function_type(Kinded::Waits(cell), &[binder(sort)], sort);
                let value = evaluated(waits, world).await?;
                let Node::Waits {
                    head: Waiting::KindHole { closure, .. },
                    ..
                } = world.store.node_as_it_stands(value)
                else {
                    panic!("a function type whose kind waits waits on its hole");
                };
                assert!(world.mentions_hole(value));
                let runs = world.store.value(Node::FunctionType {
                    kind: FunctionKind::Is(Kind::Runs),
                    closure,
                });
                require(Converts(Valued(value), Valued(runs)), true).await;
                if telling {
                    tell(acting, cell, world.solved(SolutionNode::Kind(Kind::Runs))).await;
                }
                Ok(0)
            }
            Play::KindRead => {
                // `function (x: Type) -> Type`, its kind `?k`, is a type
                // whose result is a type; the checker tells `?k` nothing.
                let waits = written.function_type(Kinded::Waits(cell), &[binder(sort)], sort);
                let asked = Asked {
                    term: waits,
                    source: Source::Written,
                    ..placed(world)
                };
                ask(world.infer(asked)).await?;
                assert_eq!(
                    crate::kind_read(asked, world).await?,
                    crate::KindRead::ResultIsAType
                );
                Ok(0)
            }
            Play::Freezes => {
                // `function (A: Type, x: A) -> ?h`, `?h` of the scope of
                // `A`, read under `x`, told `A`.
                let a = written.variable(1, 0).expect("under its binder");
                let mention = written.unknown(2, cell, &[1]).expect("under its binders");
                let type_ = written.function_type(Kind::Runs, &[binder(sort), binder(a)], mention);
                let sort_value = evaluated(sort, world).await?;
                tell(acting, cell, told_under_one(world, a, sort_value)).await;
                let imitation: Solved = head(cell).await;
                assert_eq!(world.solution_term(imitation), Some(a));
                Ok(type_.structure())
            }
        }
    }

    /// A block of one declared member, `Type`.
    fn block() -> luminus_terms::Block {
        let mut builder = TermBuilder::new();
        let member = builder.reserve();
        let sort = builder.sort(Some(Class::Free), None);
        builder.external(member, sort);
        builder.freeze().expect("a block of one member")
    }

    /// What the try of `scenario` answers, with the rules of the checker
    /// and `language`'s.
    fn run<'w, 'b: 'w, R: Rules<'w, World<'b>>>(
        language: R,
        world: &'w World<'b>,
        scenario: Scenario,
    ) -> Option<Result<u32, Refusal>> {
        let mut machine = Machine::conduct(language, world, &[posed(scenario)]);
        let ending = machine.run(1 << 20);
        assert!(!matches!(ending, Ending::Faulted), "{:?}", machine.fault());
        machine.verdict(scenario)
    }

    fn tested<'w, 'b: 'w>() -> impl Rules<'w, World<'b>> {
        crate::language()
            .feature::<Testing, _>(|feature| {
                feature.block(scenario).answer(head_of).answer(converts)
            })
            .fact::<Said>()
            .description::<TestHole>()
            .perform(played)
            .equation::<Solved, _, _>(equate)
    }

    /// The values a test's hole is told, read by the engine as the
    /// elaborator's are (`luminus_elaboration`, `unify.rs`): through the
    /// world's own reads of a solution. A part of an imitation is a hole
    /// of the test's.
    impl<'b> luminus_rules::Solution<World<'b>> for Solved {
        type Head = super::SolvedHead;
        type Described = TestHole;

        fn hole(hole: Hole, world: &World<'b>) -> Solved {
            world.solved(SolutionNode::Hole(hole))
        }

        fn shape(
            self,
            world: &World<'b>,
            parts: &mut Vec<Solved>,
        ) -> luminus_rules::Shape<Self::Head> {
            world.solution_shape(self, parts)
        }

        fn with_parts(head: Self::Head, parts: &[Solved], world: &World<'b>) -> Solved {
            world.with_parts(head, parts)
        }

        fn depth(self, world: &World<'b>) -> u32 {
            world.solution_depth(self)
        }

        fn part(
            _: Hole,
            _: Self::Head,
            _: u32,
            _: &[Hole],
            _: &World<'b>,
            _: luminus_rules::Descriptions<'_>,
        ) -> TestHole {
            TestHole
        }
    }

    /// The language's equation of two values of one hole, in the
    /// checker's world (`same_solutions`).
    #[waits]
    fn equate<'w, 'b>(
        first: Solved,
        second: Solved,
        _: Acting,
        world: &'w World<'b>,
    ) -> Result<(), Refusal> {
        crate::features::typing::same_solutions((first, second), world).await
    }

    fn told(world: &World<'_>, scenario: Scenario) -> Option<Result<u32, Refusal>> {
        run(tested(), world, scenario)
    }

    fn told_with_unify(world: &World<'_>, scenario: Scenario) -> Option<Result<u32, Refusal>> {
        let language =
            tested().feature::<Conversion, _>(|feature| feature.perform(unify_by_telling));
        run(language, world, scenario)
    }

    fn told_by_nothing(world: &World<'_>, scenario: Scenario) -> Option<Result<u32, Refusal>> {
        let language =
            tested().feature::<Conversion, _>(|feature| feature.perform(unify_by_nothing));
        run(language, world, scenario)
    }

    #[test]
    fn a_value_waits_on_a_hole_until_it_is_told() {
        let block = block();
        let world = World::new(&block);
        assert_eq!(
            told(&world, Scenario::telling(Play::Opens, true)),
            Some(Ok(0))
        );
        let world = World::new(&block);
        assert!(!matches!(
            told(&world, Scenario::telling(Play::Opens, false)),
            Some(Ok(_))
        ));
    }

    #[test]
    fn conversion_that_meets_a_hole_requires_unify() {
        let block = block();
        let world = World::new(&block);
        assert_eq!(
            told_with_unify(&world, Scenario::of(Play::Unifies)),
            Some(Ok(0))
        );
        // A rule of `Unify` that tells nothing.
        let world = World::new(&block);
        assert!(!matches!(
            told_by_nothing(&world, Scenario::of(Play::Unifies)),
            Some(Ok(_))
        ));
    }

    #[test]
    fn a_test_comparison_waits_on_a_hole() {
        let block = block();
        let world = World::new(&block);
        assert_eq!(
            told(&world, Scenario::telling(Play::Waits, true)),
            Some(Ok(0))
        );
        let world = World::new(&block);
        assert!(!matches!(
            told(&world, Scenario::telling(Play::Waits, false)),
            Some(Ok(_))
        ));
    }

    #[test]
    fn a_kind_that_waits_on_a_hole_opens_once_it_is_told() {
        let block = block();
        let world = World::new(&block);
        assert_eq!(
            told(&world, Scenario::telling(Play::KindWaits, true)),
            Some(Ok(0))
        );
        let world = World::new(&block);
        assert!(!matches!(
            told(&world, Scenario::telling(Play::KindWaits, false)),
            Some(Ok(_))
        ));
    }

    #[test]
    fn a_function_type_whose_kind_waits_is_checked_and_its_kind_left_to_the_elaborator() {
        let block = block();
        let world = World::new(&block);
        assert_eq!(told(&world, Scenario::of(Play::KindRead)), Some(Ok(0)));
    }

    #[test]
    fn a_term_with_a_hole_is_frozen_with_the_hole_read_through() {
        let block = block();
        let world = World::new(&block);
        let Some(Ok(word)) = told(&world, Scenario::of(Play::Freezes)) else {
            panic!("the try gives back its term");
        };
        let written = &world.store.written;
        let type_ = luminus_terms::GrowingTerms::<Hole>::term_of(word).expect("a term");
        let Form::FunctionType { result, .. } = written.form(type_) else {
            panic!("a function type");
        };
        let Form::Unknown { unknown: cell, .. } = written.form(result) else {
            panic!("a hole");
        };
        let a = written.variable(1, 0).expect("under its binder");
        let freeze = |type_: Term, mut builder: TermBuilder| {
            let member = builder.reserve();
            builder.external(member, type_);
            builder.freeze().expect("a block").shape()
        };
        let mut builder = TermBuilder::new();
        let frozen = written
            .write_into(
                (&mut builder, &mut luminus_terms::WrittenSites::default()),
                type_,
                &mut |hole| (hole == cell).then_some(a),
                &mut |_| None,
            )
            .expect("the hole is told");
        let mut direct = TermBuilder::new();
        let sort = direct.sort(None, None);
        let a = direct.bind();
        let a_type = direct.variable(a);
        let x = direct.bind();
        let result = direct.variable(a);
        let expected = direct.function_type(
            Kind::Runs,
            &[(a, binder(sort)), (x, binder(a_type))],
            result,
        );
        assert!(freeze(frozen, builder) == freeze(expected, direct));
    }
}
