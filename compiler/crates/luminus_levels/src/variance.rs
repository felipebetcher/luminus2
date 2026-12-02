//! The variance of a level (`language/theory.md`, Variance): how the
//! levels at a path under two mentions made one compare.
//!
//! **Where each site stands** is found by one walk of the terms of a
//! block (`places`), O(the terms) in time and in space. **The variance
//! of a path** is the place of its first site joined with the variance
//! below it, each suffix of the path found once, from the last site
//! back: O(depth squared) lookups (`variance`).

use luminus_structures::Set;
use luminus_terms::{
    Block, Declaration, Form, Member, OneKind, Place, Primitive, Read, SequenceStatement, Site,
    Term, Variance,
};

use crate::Wrong;
use crate::table::block_at;

/// How the levels at a path under two mentions that are one compare.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Relation {
    Unrelated,
    Equal,
    /// The level under the left mention is at most the one under the
    /// right mention.
    AtMost,
}

pub(crate) fn relation(kind: OneKind, member: Member, variance: Variance) -> Relation {
    match variance {
        Variance::Irrelevant => Relation::Unrelated,
        Variance::Binder(of) if kind == OneKind::Calls && of == member => Relation::Unrelated,
        Variance::Covariant if kind == OneKind::Fits => Relation::AtMost,
        Variance::Binder(_) | Variance::Covariant | Variance::Invariant => Relation::Equal,
    }
}

fn join(left: Variance, right: Variance) -> Variance {
    match (left, right) {
        (Variance::Irrelevant, other) | (other, Variance::Irrelevant) => other,
        (left, right) if left == right => left,
        _ => Variance::Invariant,
    }
}

/// The variance of a level of the block a mention reads, seen from where
/// the mention stands.
fn under_mention(place: Place, target: Member, inner: Variance) -> Variance {
    let inner = match inner {
        Variance::Irrelevant => return Variance::Irrelevant,
        // A binder level is irrelevant in a call that gives every
        // argument, and invariant elsewhere.
        Variance::Binder(of) if place.called && of == target => return Variance::Irrelevant,
        Variance::Binder(_) => Variance::Invariant,
        other @ (Variance::Covariant | Variance::Invariant) => other,
    };
    match place.variance {
        Variance::Irrelevant => Variance::Irrelevant,
        Variance::Binder(of) => Variance::Binder(of),
        Variance::Covariant if inner == Variance::Covariant => Variance::Covariant,
        Variance::Covariant | Variance::Invariant => Variance::Invariant,
    }
}

/// The variance of a path in a block: the place of its first site with
/// the variance below it, joined with the place of each site of the block
/// that names a part of the path.
///
/// The variance below a site is that of the rest of the path in the block
/// the site reads, and a site the block names on the way asks the
/// variance of the rest past it in the block it reads: each is the
/// variance of a suffix of the path, read in the block the path reaches
/// there. So they are found once each, from the last site back, in a
/// loop: O(depth squared) lookups, and the stack of the thread does not
/// grow with the path.
///
/// # Errors
///
/// `Malformed` where a site on the way is of no mention.
pub(crate) fn variance(block: &Block, sites: &[Site]) -> Result<Variance, Wrong> {
    if sites.is_empty() {
        return Err(Wrong::malformed());
    }
    // The block each site is read in, and the member it mentions there.
    let mut blocks: Vec<&Block> = vec![block];
    let mut targets = Vec::with_capacity(sites.len());
    for site in &sites[..sites.len() - 1] {
        let (next, target) = block_at(blocks[blocks.len() - 1], *site)?;
        blocks.push(next.as_ref());
        targets.push(target);
    }
    // The variance of each suffix, the shortest first.
    let mut suffixes = vec![Variance::Irrelevant; sites.len()];
    for start in (0..sites.len()).rev() {
        suffixes[start] = suffix(&blocks, &targets, sites, &suffixes, start)?;
    }
    Ok(suffixes[0])
}

/// The variance of the path from `start`, read in the block it reaches
/// there, given the variance of every longer start.
fn suffix(
    blocks: &[&Block],
    targets: &[Member],
    sites: &[Site],
    suffixes: &[Variance],
    start: usize,
) -> Result<Variance, Wrong> {
    let block = blocks[start];
    let place = block.levels().place(sites[start]);
    if start + 1 == sites.len() {
        return Ok(place.variance);
    }
    let mut found = under_mention(place, targets[start], suffixes[start + 1]);
    // A term of the block may write the path itself, or a mention on it.
    let mut named = sites[start];
    for (position, inner) in sites[start + 1..].iter().enumerate() {
        let Some(site) = block.path_site(named, *inner) else {
            break;
        };
        let place = block.levels().place(site);
        let at = start + 1 + position;
        if at + 1 == sites.len() {
            found = join(found, place.variance);
        } else if place != Place::NOWHERE {
            found = join(found, under_mention(place, targets[at], suffixes[at + 1]));
        }
        named = site;
    }
    Ok(found)
}

/// Where a term stands, for the variance of the sites it writes.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Standing {
    Irrelevant,
    Binder(Member),
    Covariant,
    Invariant,
}

impl Standing {
    fn variance(self) -> Variance {
        match self {
            Self::Irrelevant => Variance::Irrelevant,
            Self::Binder(member) => Variance::Binder(member),
            Self::Covariant => Variance::Covariant,
            Self::Invariant => Variance::Invariant,
        }
    }

    /// Where a part stands that is no sort at a covariant place.
    fn inside(self) -> Self {
        match self {
            Self::Covariant => Self::Invariant,
            other @ (Self::Irrelevant | Self::Binder(_) | Self::Invariant) => other,
        }
    }
}

/// Where each site of a block stands, by the index of the site
/// (`language/theory.md`, Variance): one walk of the declared types and
/// the bodies, each term once for each way it stands; none for a site no
/// term of a member writes, which no mention reads (`luminus_terms`,
/// `Levels`). O(the terms) in time and in space.
#[must_use]
pub(crate) fn places(block: &Block) -> Vec<Option<Place>> {
    let mut places: Vec<Option<Place>> = Vec::new();
    let mut seen = Set::default();
    let mut work: Vec<(Term, Standing, bool)> = Vec::new();
    for member in block.members() {
        let Some(declaration) = block.declaration(member) else {
            continue;
        };
        match declaration {
            Declaration::Former { type_, .. } | Declaration::External { type_, .. } => {
                work.push((type_, Standing::Irrelevant, false));
            }
            Declaration::StaticCell { type_, call } => {
                work.push((type_, Standing::Irrelevant, false));
                work.push((call, Standing::Irrelevant, false));
            }
            Declaration::Constructor { type_, former, .. } => {
                let parameters = match block.declaration(former).map(Declaration::type_) {
                    Some(former) => match block.form(former) {
                        Form::FunctionType { binders, .. } => binders.len(),
                        Form::Variable(_)
                        | Form::Mention(..)
                        | Form::Sort(..)
                        | Form::Function { .. }
                        | Form::Application { .. }
                        | Form::Sequence { .. }
                        | Form::TupleType { .. }
                        | Form::Tuple { .. }
                        | Form::Projection { .. }
                        | Form::Primitive { .. }
                        | Form::Cast { .. }
                        | Form::Decided { .. }
                        | Form::Ap { .. }
                        | Form::Number { .. }
                        | Form::Offset { .. }
                        | Form::List { .. }
                        | Form::Unknown { .. } => 0,
                    },
                    None => 0,
                };
                match block.form(type_) {
                    Form::FunctionType {
                        binders, result, ..
                    } => {
                        for position in 0..binders.len() {
                            let binder = binders.get(position);
                            let standing = if position < parameters {
                                Standing::Irrelevant
                            } else {
                                Standing::Covariant
                            };
                            work.push((binder.type_, standing, false));
                            if let luminus_terms::Default::Given(default) = binder.default {
                                work.push((default, standing.inside(), false));
                            }
                        }
                        work.push((result, Standing::Irrelevant, false));
                    }
                    Form::Variable(_)
                    | Form::Mention(..)
                    | Form::Sort(..)
                    | Form::Function { .. }
                    | Form::Application { .. }
                    | Form::Sequence { .. }
                    | Form::TupleType { .. }
                    | Form::Tuple { .. }
                    | Form::Projection { .. }
                    | Form::Primitive { .. }
                    | Form::Cast { .. }
                    | Form::Decided { .. }
                    | Form::Ap { .. }
                    | Form::Number { .. }
                    | Form::Offset { .. }
                    | Form::List { .. }
                    | Form::Unknown { .. } => work.push((type_, Standing::Irrelevant, false)),
                }
            }
            Declaration::Declared { type_ } | Declaration::Definition { type_, .. } => {
                let leading = Standing::Binder(member);
                let mut function = |term: Term, inside: Standing| match block.form(term) {
                    Form::FunctionType {
                        binders,
                        result: under,
                        ..
                    }
                    | Form::Function {
                        binders,
                        body: under,
                        ..
                    } => {
                        for position in 0..binders.len() {
                            let binder = binders.get(position);
                            work.push((binder.type_, leading, false));
                            if let luminus_terms::Default::Given(default) = binder.default {
                                work.push((default, leading, false));
                            }
                        }
                        work.push((under, inside, false));
                    }
                    Form::Variable(_)
                    | Form::Mention(..)
                    | Form::Sort(..)
                    | Form::Application { .. }
                    | Form::Sequence { .. }
                    | Form::TupleType { .. }
                    | Form::Tuple { .. }
                    | Form::Projection { .. }
                    | Form::Primitive { .. }
                    | Form::Cast { .. }
                    | Form::Decided { .. }
                    | Form::Ap { .. }
                    | Form::Number { .. }
                    | Form::Offset { .. }
                    | Form::List { .. }
                    | Form::Unknown { .. } => work.push((term, inside, false)),
                };
                function(type_, Standing::Invariant);
                if let Declaration::Definition { body, .. } = declaration {
                    // A level only the body of a lemma names is the
                    // block's to choose.
                    let standing = if block.gives_proof(member) {
                        Standing::Irrelevant
                    } else {
                        Standing::Covariant
                    };
                    function(body, standing);
                }
            }
        }
    }
    let note = |places: &mut Vec<Option<Place>>, site: Site, standing: Standing, called| {
        if places.len() <= site.index() {
            places.resize(site.index() + 1, None);
        }
        let place = &mut places[site.index()];
        *place = Some(match *place {
            None => Place {
                variance: standing.variance(),
                called,
            },
            Some(before) => Place {
                variance: join(before.variance, standing.variance()),
                called: before.called && called,
            },
        });
    };
    while let Some((term, standing, callee)) = work.pop() {
        if !seen.insert((term, standing, callee)) {
            continue;
        }
        // What a member that gives a proof is called on, and a proof
        // the checker wrote, name levels that are the block's to choose.
        let gives_proof = |target| match target {
            luminus_terms::Target::Own(member) => block.gives_proof(member),
            luminus_terms::Target::Imported(import) => {
                let (other, member) = block.imported(import);
                other.gives_proof(member)
            }
        };
        let proof = match block.form(term) {
            Form::Ap { .. } => true,
            Form::Application { function, .. } => {
                matches!(block.form(function.term()), Form::Mention(target, _) if gives_proof(target))
            }
            Form::Variable(_)
            | Form::Mention(..)
            | Form::Sort(..)
            | Form::FunctionType { .. }
            | Form::Function { .. }
            | Form::Sequence { .. }
            | Form::TupleType { .. }
            | Form::Tuple { .. }
            | Form::Projection { .. }
            | Form::Primitive { .. }
            | Form::Cast { .. }
            | Form::Decided { .. }
            | Form::Number { .. }
            | Form::Offset { .. }
            | Form::List { .. }
            | Form::Unknown { .. } => false,
        };
        let standing = if proof {
            Standing::Irrelevant
        } else {
            standing
        };
        let inside = standing.inside();
        match block.form(term) {
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => {
                work.push((from, inside, false));
                work.push((to, inside, false));
                work.push((proof.term(), Standing::Irrelevant, false));
                work.push((value, inside, false));
            }
            Form::Ap {
                family,
                left,
                right,
                proof,
            } => {
                for part in [family.term(), left, right, proof] {
                    work.push((part, Standing::Irrelevant, false));
                }
            }
            Form::Decided { goal, .. } => work.push((goal, Standing::Irrelevant, false)),
            Form::Variable(_) | Form::Unknown { .. } | Form::Mention(_, None) => {}
            Form::Sort(_, None) => {}
            Form::Sort(_, Some(site)) => note(&mut places, site, standing, true),
            Form::Mention(_, Some(site)) => note(&mut places, site, standing, callee),
            Form::Application {
                function,
                arguments,
            } => {
                // What a decided proof is applied to, its locals and its
                // hypotheses, stands only in a proof.
                let inside = match block.form(function.term()) {
                    Form::Mention(..) => {
                        work.push((function.term(), standing, true));
                        inside
                    }
                    Form::Decided { .. } => {
                        work.push((function.term(), inside, false));
                        Standing::Irrelevant
                    }
                    Form::Variable(_)
                    | Form::Sort(..)
                    | Form::FunctionType { .. }
                    | Form::Function { .. }
                    | Form::Application { .. }
                    | Form::Sequence { .. }
                    | Form::TupleType { .. }
                    | Form::Tuple { .. }
                    | Form::Projection { .. }
                    | Form::Primitive { .. }
                    | Form::Cast { .. }
                    | Form::Ap { .. }
                    | Form::Number { .. }
                    | Form::Offset { .. }
                    | Form::List { .. }
                    | Form::Unknown { .. } => {
                        work.push((function.term(), inside, false));
                        inside
                    }
                };
                work.extend(arguments.iter().map(|argument| (argument, inside, false)));
            }
            Form::FunctionType {
                binders, result, ..
            } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    work.push((binder.type_, inside, false));
                    if let luminus_terms::Default::Given(default) = binder.default {
                        work.push((default, inside, false));
                    }
                }
                work.push((result, standing, false));
            }
            Form::Function { binders, body, .. } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    work.push((binder.type_, inside, false));
                    if let luminus_terms::Default::Given(default) = binder.default {
                        work.push((default, inside, false));
                    }
                }
                work.push((body, inside, false));
            }
            Form::TupleType { binders } => {
                for position in 0..binders.len() {
                    let binder = binders.get(position);
                    work.push((binder.type_, inside, false));
                    if let luminus_terms::Default::Given(default) = binder.default {
                        work.push((default, inside, false));
                    }
                }
            }
            Form::Tuple { fields } => {
                work.extend(fields.iter().map(|field| (field, inside, false)));
            }
            Form::Projection { value, .. } => work.push((value.term(), inside, false)),
            // The length of a list seen as an array is a proof, and the
            // mention of `array_length` reads it.
            Form::Primitive {
                type_,
                primitive:
                    Primitive::Sized {
                        cells,
                        proof,
                        statement,
                    },
            } => {
                work.push((type_, inside, false));
                work.push((cells.term(), inside, false));
                work.push((proof, Standing::Irrelevant, false));
                work.push((statement.term(), Standing::Irrelevant, false));
            }
            Form::Primitive { type_, primitive } => {
                work.push((type_, inside, false));
                primitive.parts(|part| work.push((part, inside, false)));
            }
            Form::Number { type_, .. } => work.push((type_, inside, false)),
            Form::Offset { type_, rest, .. } => {
                work.push((type_, inside, false));
                work.push((rest, inside, false));
            }
            Form::List { type_, items } => {
                work.push((type_, inside, false));
                work.extend(items.iter().map(|item| (item, inside, false)));
            }
            Form::Sequence { statements, result } => {
                for statement in statements.iter() {
                    match statement {
                        SequenceStatement::Bind { type_, value, .. }
                        | SequenceStatement::Join { type_, value, .. } => {
                            work.push((type_, inside, false));
                            work.push((value, inside, false));
                        }
                        SequenceStatement::Open { value, .. } => {
                            work.push((value.term(), inside, false));
                        }
                        SequenceStatement::Case(case) => {
                            work.push((case.scrutinee.term(), inside, false));
                            // The type of a hypothesis is the type of a
                            // proof.
                            work.extend(
                                statement
                                    .stated()
                                    .map(|(type_, _)| (type_, Standing::Irrelevant, false)),
                            );
                            let arms = std::iter::once(case.motive)
                                .chain(case.branches.iter().map(|(_, branch)| branch))
                                .chain(case.default);
                            for branch in arms {
                                let form = block.branch_form(branch);
                                work.push((form.body, inside, false));
                                work.extend(
                                    form.hypotheses
                                        .iter()
                                        .map(|type_| (type_, Standing::Irrelevant, false)),
                                );
                            }
                            // The branch that respects the relation is a
                            // proof whole, the types of its hypotheses with
                            // its body.
                            if let Some(respects) = case.respects {
                                work.extend(
                                    block
                                        .branch_form(respects)
                                        .parts()
                                        .map(|(part, _)| (part, Standing::Irrelevant, false)),
                                );
                            }
                        }
                    }
                }
                if let Some(result) = result {
                    work.push((result, inside, false));
                }
            }
        }
    }
    places.resize(block.sites() as usize, None);
    places
}
