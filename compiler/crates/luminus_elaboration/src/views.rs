//! The facts the checker states through a view (`language/proofs.md`,
//! Decided arithmetic, Terms and Hypotheses): a type has the view the
//! table of instances holds at its former (`View` of the prelude), which
//! gives the number of a value in `Natural` or `Integer`. Where the
//! arithmetic does not decide a goal, each atom it reads that is the
//! number of a value through its view is stated in its range, and each
//! equation and difference in scope of two values of a type with a view
//! is stated of their numbers. Each is a call of a lemma of the prelude
//! over the view (`number_in_range`, `equal_have_equal_numbers`,
//! `differing_have_differing_numbers`), written with its proof, a
//! hypothesis of the `decided` term (`decided.rs`, `Hypothesis::Given`),
//! its type read off the lemma's at the values: nothing of a library type
//! is named here, and the checker reads the fact as any hypothesis.
//!
//! Time: for each atom and each hypothesis, a lookup of the table and a
//! lemma written. Space: the facts.

use std::sync::Arc;

use luminus_checker::{
    Comparison, Elimination, Node, Reader, Scope, Value, Wrong, atoms_read, value_at,
};
use luminus_elaborator::{InstanceAt, Role};
use luminus_rules::{Array, Hole, Refusal, indices, region, waits};
use luminus_terms::{Known, Member, SourcePlace, Target, Term};

use crate::Elaborating;
use crate::closure::{called_type, writer_at};
use crate::decided::Hypothesis;
use crate::holes::HoleDescription;
use crate::rename::{Inversion, Unifying};

/// Where the facts of a hole are read and written: its scope, its member,
/// the walks that write a value back there, and the place its mentions
/// are written at.
#[derive(Clone, Copy)]
struct Here<'w, 'b> {
    world: &'w Elaborating<'b>,
    reader: Reader<'w, 'b>,
    scope: Scope,
    member: Member,
    writing: Unifying<'w, 'b>,
    inversion: Inversion<'w>,
    place: SourcePlace,
}

impl<'w, 'b> Here<'w, 'b> {
    fn fault(self, wrong: Wrong) -> Refusal {
        self.world.world.member_fault(self.member, wrong)
    }

    /// `value` written at the scope; none where the walks write no term.
    #[waits]
    fn written(self, value: Value) -> Result<Option<Term>, Refusal> {
        let renamed = self
            .writing
            .rename(value, self.inversion)
            .await
            .map_err(|wrong| self.fault(wrong))?;
        Ok(renamed.ok())
    }

    /// The value of `term`, written at the scope.
    #[waits]
    fn value(self, term: Term) -> Result<Value, Refusal> {
        let checker = &self.world.world;
        value_at(checker.asked_at(self.scope, term), term, checker).await
    }

    /// The mention of the member that plays `role`, and the member as a
    /// value is a call of it: its global and instance.
    #[waits]
    fn played(
        self,
        role: Role,
    ) -> Result<Option<(Term, luminus_checker::Global, luminus_checker::Instance)>, Refusal> {
        let (names, program) = (self.world.syntax.names, self.world.syntax.program);
        let Some((block, member)) = names.role_played(program, role) else {
            return Ok(None);
        };
        Ok(self.mentioned(block, member).await?)
    }

    /// The mention of `member` of `block` at the place, with its global
    /// and instance.
    #[waits]
    fn mentioned(
        self,
        block: &'w Arc<luminus_terms::Block>,
        member: Member,
    ) -> Result<Option<(Term, luminus_checker::Global, luminus_checker::Instance)>, Refusal> {
        let written = self.world.world.growing();
        let mention = written.mention(Target::Imported(written.import(block, member)), self.place);
        let luminus_terms::Form::Mention(target, site) = written.form(mention) else {
            return Ok(None);
        };
        let (global, instance) = self.reader.global(
            luminus_checker::Source::Written,
            luminus_checker::Instance::OWN,
            target,
            site,
        );
        Ok(Some((mention, global, instance)))
    }

    /// The result type of `global` under `instance` at `values`; none
    /// where its type is no function type of as many binders.
    #[waits]
    fn result_at(
        self,
        (global, instance): (luminus_checker::Global, luminus_checker::Instance),
        values: &'w [Value],
    ) -> Result<Option<Value>, Refusal> {
        let reader = self.reader;
        let fault = move |wrong| self.fault(wrong);
        let declared = reader
            .declared_type(global, instance)
            .await
            .map_err(fault)?;
        let declared = reader.weak_head(declared).await.map_err(fault)?;
        match reader.store().node(declared) {
            Node::FunctionType { closure, .. } if reader.binders(closure) == values.len() => {
                Ok(Some(reader.result(closure, values).await.map_err(fault)?))
            }
            _ if values.is_empty() => Ok(Some(declared.value())),
            _ => Ok(None),
        }
    }
}

/// A view: its term at the hole's scope and its value, the type it views
/// and its number system, each with its term.
#[derive(Clone, Copy)]
struct ViewOf {
    term: Term,
    value: Value,
    of: (Value, Term),
    system: (Value, Term),
}

/// The facts stated through views for the goal `goal` of the hole `cell`,
/// whose hypotheses in scope are `hypotheses`, each written with its type,
/// the places `refined` says written through.
#[waits]
pub(crate) fn facts<'w, 'b>(
    world: &'w Elaborating<'b>,
    (cell, hole): (Hole, HoleDescription),
    (goal, refined): (Value, Array<bool>),
    hypotheses: Array<(Term, Value)>,
) -> Result<Array<Hypothesis>, Refusal> {
    let checker = &world.world;
    let (under, member) = checker.scope_parts(hole.scope);
    let reader = Reader::of(checker, under).in_run(region().await);
    let mut facts: Array<Hypothesis> = Array::new();
    let (Some((writing, inversion)), Some(place)) = (
        writer_at(world, reader, (cell, refined)),
        world.made_at(hole.stands).1,
    ) else {
        return Ok(facts);
    };
    let here = Here {
        world,
        reader,
        scope: hole.scope,
        member,
        writing,
        inversion,
        place,
    };
    let fault = move |wrong| here.fault(wrong);
    // The ranges of the atoms that are numbers through a view.
    let Some(type_cell) = hole.type_ else {
        return Ok(facts);
    };
    let depth = checker.scope_depth(hole.scope);
    let type_term =
        crate::decided::mention(world, type_cell, depth).map_err(|()| fault(Wrong::Malformed))?;
    let types = Array::of(
        hypotheses.read(world).iter().map(|&(_, type_)| type_),
        world,
    );
    let asked = checker.asked_at(hole.scope, type_term);
    let atoms = atoms_read(asked, (goal, types), checker)
        .await?
        .unwrap_or_default();
    for at in indices(0..atoms.len()) {
        let atom = reader
            .weak_head(atoms.read(world)[at])
            .await
            .map_err(fault)?;
        let store = reader.store();
        let Node::Waits { spine, .. } = store.node(atom) else {
            continue;
        };
        let Some(&Elimination::Apply(arguments)) = store.eliminations(spine).first() else {
            continue;
        };
        let Some(&value) = store.list(arguments).last() else {
            continue;
        };
        let Some(type_) = called_type(reader, value).await.map_err(fault)? else {
            continue;
        };
        let Some(view) = view_of(here, type_).await? else {
            continue;
        };
        // The atom is the number of the value through the view.
        let number = reader.project(view.value, 0).await.map_err(fault)?;
        let numbered = reader
            .apply(number, reader.region.freeze(&[value]))
            .await
            .map_err(fault)?;
        if !reader
            .compare(reader.depth, numbered, atom.value(), Comparison::Same)
            .await
            .map_err(fault)?
        {
            continue;
        }
        let Some(written) = here.written(value).await? else {
            continue;
        };
        let given = Array::of([(value, written)], world);
        if let Some(fact) = lemma(here, (Role::ViewInRange, view), given).await? {
            facts = facts.with(fact, world);
        }
    }
    // The equations and the differences in scope at a type with a view.
    for at in indices(0..hypotheses.len()) {
        let (term, type_) = hypotheses.read(world)[at];
        let Some((role, of, left, right)) = related(reader, type_).await.map_err(fault)? else {
            continue;
        };
        let Some(view) = view_of(here, of).await? else {
            continue;
        };
        let (Some(left_term), Some(right_term)) =
            (here.written(left).await?, here.written(right).await?)
        else {
            continue;
        };
        let proof = here.value(term).await?;
        let given = Array::of(
            [(left, left_term), (right, right_term), (proof, term)],
            world,
        );
        if let Some(fact) = lemma(here, (role, view), given).await? {
            facts = facts.with(fact, world);
        }
    }
    Ok(facts)
}

/// What a hypothesis's type relates: the lemma of an `Equal`, of its
/// negation or of the negation of that, its type and its two sides.
#[waits]
fn related<'w, 'b>(
    reader: Reader<'w, 'b>,
    type_: Value,
) -> Result<Option<(Role, Value, Value, Value)>, Wrong> {
    let head = reader.weak_head(type_).await?;
    if let Some([of, left, right]) = equal_of(reader, head.value()) {
        return Ok(Some((Role::ViewEqual, of, left, right)));
    }
    let Some(refuted) = refuted(reader, head.value()).await? else {
        return Ok(None);
    };
    let refuted = reader.weak_head(refuted).await?;
    if let Some([of, left, right]) = equal_of(reader, refuted.value()) {
        return Ok(Some((Role::ViewDiffer, of, left, right)));
    }
    let Some(twice) = refuted_value(reader, refuted.value()).await? else {
        return Ok(None);
    };
    let twice = reader.weak_head(twice).await?;
    Ok(equal_of(reader, twice.value())
        .map(|[of, left, right]| (Role::ViewNotDiffer, of, left, right)))
}

/// What a function type of one binder to `Empty` refutes: the type of its
/// binder. None for any other value.
#[waits]
fn refuted<'w, 'b>(reader: Reader<'w, 'b>, head: Value) -> Result<Option<Value>, Wrong> {
    let store = reader.store();
    let Node::FunctionType { closure, .. } = store.node_as_it_stands(head) else {
        return Ok(None);
    };
    if reader.binders(closure) != 1 {
        return Ok(None);
    }
    let binder = reader.binder_type(closure, &[]).await?;
    let inside = Reader {
        context: reader.world.bind(reader.context, binder, None),
        depth: reader.depth + 1,
        ..reader
    };
    let variable = reader.region.freeze(&[store.variable(reader.depth)]);
    let result = inside.result(closure, variable).await?;
    let result = inside.weak_head(result).await?;
    let empty = matches!(
        store.node(result),
        Node::Rigid { global, .. } if reader.known(global) == Some(Known::Empty)
    );
    Ok(empty.then_some(binder))
}

/// `refuted` of a value read at its weak head.
#[waits]
fn refuted_value<'w, 'b>(reader: Reader<'w, 'b>, value: Value) -> Result<Option<Value>, Wrong> {
    let head = reader.weak_head(value).await?;
    refuted(reader, head.value()).await
}

/// An `Equal` at its weak head, at its three arguments.
fn equal_of(reader: Reader<'_, '_>, head: Value) -> Option<[Value; 3]> {
    let Node::Rigid {
        global, arguments, ..
    } = reader.store().node_as_it_stands(head)
    else {
        return None;
    };
    if !matches!(reader.known(global), Some(Known::Equal { .. })) {
        return None;
    }
    match *reader.store().list(arguments) {
        [of, left, right] => Some([of, left, right]),
        _ => None,
    }
}

/// The view of `type_`: the instance the table holds at the slot of `View`
/// and the former of the type, applied to the arguments of the former,
/// where its number system is the `Natural` or the `Integer`. None where
/// the table holds none, or the type is no former applied.
#[waits]
fn view_of<'w, 'b>(here: Here<'w, 'b>, type_: Value) -> Result<Option<ViewOf>, Refusal> {
    let (world, reader) = (here.world, here.reader);
    let checker = &world.world;
    let (names, program) = (world.syntax.names, world.syntax.program);
    let fault = move |wrong| here.fault(wrong);
    let store = reader.store();
    // A `type` or a declared former, applied.
    let of = reader.weak_head(type_).await.map_err(fault)?;
    let (global, arguments) = match store.node(of) {
        Node::Rigid {
            global, arguments, ..
        } => (global, arguments),
        Node::Waits {
            head: luminus_checker::Head::Global(global, _),
            spine,
        } => match store.eliminations(spine)[..] {
            [Elimination::Apply(arguments)] => (global, arguments),
            _ => return Ok(None),
        },
        _ => return Ok(None),
    };
    let Some(former_block) = checker.imported_block(global.source) else {
        return Ok(None);
    };
    let Some((trait_block, trait_member)) = names.role_played(program, Role::View) else {
        return Ok(None);
    };
    let slot = (
        (Arc::as_ptr(trait_block) as usize, trait_member),
        (Arc::as_ptr(former_block) as usize, global.member),
    );
    let InstanceAt::Declared(block, member) = names.instance_at(program, slot) else {
        return Ok(None);
    };
    let Some((mention, instance_global, instance)) = here.mentioned(block, member).await? else {
        return Ok(None);
    };
    let arguments = reader.region.freeze(store.list(arguments));
    let mut terms: Array<Term> = Array::new();
    for at in indices(0..arguments.len()) {
        let Some(term) = here.written(arguments[at]).await? else {
            return Ok(None);
        };
        terms = terms.with(term, world);
    }
    let written = checker.growing();
    let term = match terms.is_empty() {
        true => mention,
        false => written.application(mention, terms.read(world)),
    };
    let value = here.value(term).await?;
    // The system the view's type gives: `View(T, N)`.
    let Some(view_type) = here
        .result_at((instance_global, instance), arguments)
        .await?
    else {
        return Ok(None);
    };
    let view_type = reader.weak_head(view_type).await.map_err(fault)?;
    let Node::Rigid {
        arguments: given, ..
    } = store.node(view_type)
    else {
        return Ok(None);
    };
    let &[_, system] = store.list(given) else {
        return Ok(None);
    };
    let system_head = reader.weak_head(system).await.map_err(fault)?;
    let numbers = matches!(
        store.node(system_head),
        Node::Rigid { global, .. }
            if matches!(reader.known(global), Some(Known::Natural | Known::Integer { .. }))
    );
    if !numbers {
        return Ok(None);
    }
    let (Some(of_term), Some(system_term)) =
        (here.written(type_).await?, here.written(system).await?)
    else {
        return Ok(None);
    };
    Ok(Some(ViewOf {
        term,
        value,
        of: (type_, of_term),
        system: (system, system_term),
    }))
}

/// The lemma that plays `role`, over the view and then `values`, each
/// with its term: the fact, its proof and its type, read off the lemma's
/// at the values. None where no lemma plays the role.
#[waits]
fn lemma<'w, 'b>(
    here: Here<'w, 'b>,
    (role, view): (Role, ViewOf),
    values: Array<(Value, Term)>,
) -> Result<Option<Hypothesis>, Refusal> {
    let world = here.world;
    let Some((mention, global, instance)) = here.played(role).await? else {
        return Ok(None);
    };
    let given = Array::of(
        [view.of, view.system, (view.value, view.term)]
            .into_iter()
            .chain(values.read(world).iter().copied()),
        world,
    );
    let proof = {
        let terms: Vec<Term> = given.read(world).iter().map(|&(_, term)| term).collect();
        world.world.growing().application(mention, &terms)
    };
    let values = here.reader.region.freeze(
        &given
            .read(world)
            .iter()
            .map(|&(value, _)| value)
            .collect::<Vec<Value>>(),
    );
    let Some(type_) = here.result_at((global, instance), values).await? else {
        return Ok(None);
    };
    Ok(Some(Hypothesis::Given(proof, type_)))
}
