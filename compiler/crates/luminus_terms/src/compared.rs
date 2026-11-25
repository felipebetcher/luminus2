//! The order by structure of two terms of one store, and of two of its
//! sites (`luminus_structures`, `LocalStore`): what a `Term` and a `Site`
//! compare by, since each is a number of its store alone. A frozen block
//! and the store that grows are each a local store; whoever holds a term
//! names its store in an earlier field (`#[store]`).
//!
//! Two terms compare form by form from their roots: the form, in the
//! order `Form` declares it; then its data, a name by its text, a site and
//! an unknown by the store's own order; then its parts in the order of the
//! one table of parts (`Form::parts_as`). Two terms that are one term of
//! the store are equal at once, with no walk. The walk keeps the pairs
//! still to compare on a stack of its own.
//!
//! A site in a term compares in the local store in force, which says where
//! the sites of the term's block are (a block's sites may be numbered in
//! another store than its terms). A site of a frozen block compares by its
//! index, which freezing numbers as its walk meets it. A site of the store that grows compares by where
//! it was made (`SiteMade`): a place, then an unknown told, then a path,
//! whose second site is of the block the first one's mention names.
//!
//! Time: the nodes the two terms share as a prefix, up to the first
//! difference or the first node they share. Space: the parts waiting on
//! the stack.

use std::any::TypeId;
use std::cmp::Ordering;

use luminus_structures::{ContentOrder, Contents, LocalStore, Name};

use crate::form::{
    Binder, Binders, Branch, BranchForm, BranchNames, Default, Ends, Form, Kinded, Read,
    SequenceStatement, Site, Target, Term,
};
use crate::growing::{GrowingTerms, SiteMade};
use crate::{Block, Import, Never};

/// What a store gives the walk of two of its terms.
trait Walked {
    type Unknown: Copy;
    fn form(&self, term: Term) -> Form<'_, Self::Unknown>;
    fn branch_form(&self, branch: Branch) -> BranchForm<'_>;
    fn text(&self, name: Name) -> &str;
    fn sites(&self, one: Site, other: Site, contents: &Contents<'_>) -> Ordering;
    fn unknowns(
        &self,
        one: Self::Unknown,
        other: Self::Unknown,
        contents: &Contents<'_>,
    ) -> Ordering;
}

impl Walked for Block {
    type Unknown = Never;
    fn form(&self, term: Term) -> Form<'_, Never> {
        Read::form(self, term)
    }
    fn branch_form(&self, branch: Branch) -> BranchForm<'_> {
        Read::branch_form(self, branch)
    }
    fn text(&self, name: Name) -> &str {
        Read::text(self, name)
    }
    fn sites(&self, one: Site, other: Site, _: &Contents<'_>) -> Ordering {
        one.index().cmp(&other.index())
    }
    fn unknowns(&self, one: Never, _: Never, _: &Contents<'_>) -> Ordering {
        match one {}
    }
}

impl<U: ContentOrder + Copy + Eq + std::hash::Hash + luminus_structures::Shareable> Walked
    for GrowingTerms<U>
{
    type Unknown = U;
    fn form(&self, term: Term) -> Form<'_, U> {
        GrowingTerms::form(self, term)
    }
    fn branch_form(&self, branch: Branch) -> BranchForm<'_> {
        GrowingTerms::branch_form(self, branch)
    }
    fn text(&self, name: Name) -> &str {
        GrowingTerms::text(self, name)
    }
    /// Two sites by how each was made: written, told, then a path; two
    /// paths by their parents, then by their inner sites in the block the
    /// parents read. A path's parent may be a path again, as deep as the
    /// program reads blocks through mentions, so the parents are walked
    /// down in a loop, the two chains side by side, to where they first
    /// differ in kind or are one, and the inner sites compared back up.
    fn sites(&self, one: Site, other: Site, contents: &Contents<'_>) -> Ordering {
        let rank = |made: &SiteMade<U>| match made {
            SiteMade::Written(..) => 0,
            SiteMade::Told(..) => 1,
            SiteMade::Path(..) => 2,
        };
        let import_index = |import: Option<Import>| import.map(|import| import.index());
        // The pairs of paths walked through, the outermost first.
        let mut paths: Vec<(Site, Site, Site)> = Vec::new();
        let (mut one, mut other) = (one, other);
        let at_root = loop {
            if one == other {
                break Ordering::Equal;
            }
            let (first, second) = (self.site_made(one), self.site_made(other));
            let order = rank(&first).cmp(&rank(&second));
            if order != Ordering::Equal {
                break order;
            }
            match (first, second) {
                (
                    SiteMade::Written(place, import),
                    SiteMade::Written(other_place, other_import),
                ) => {
                    break (place.statement, place.node)
                        .cmp(&(other_place.statement, other_place.node))
                        .then(import_index(import).cmp(&import_index(other_import)));
                }
                (SiteMade::Told(unknown, import), SiteMade::Told(other_unknown, other_import)) => {
                    break unknown
                        .content_cmp(&other_unknown, contents)
                        .then(import_index(import).cmp(&import_index(other_import)));
                }
                (SiteMade::Path(parent, inner), SiteMade::Path(other_parent, other_inner)) => {
                    paths.push((parent, inner, other_inner));
                    (one, other) = (parent, other_parent);
                }
                _ => unreachable!("two sites of one rank"),
            }
        };
        // Equal parents name one mention, so one block, where the inner
        // sites are compared, the innermost parents first.
        paths
            .iter()
            .rev()
            .fold(at_root, |order, &(parent, inner, other_inner)| {
                order.then_with(|| {
                    let import = self
                        .of_site(parent)
                        .mentioned
                        .expect("a path stands under a mention of another block");
                    let block: &Block = self.imported(import).0;
                    Walked::sites(block, inner, other_inner, contents)
                })
            })
    }
    fn unknowns(&self, one: U, other: U, contents: &Contents<'_>) -> Ordering {
        one.content_cmp(&other, contents)
    }
}

impl LocalStore for Block {
    fn compare(&self, kind: TypeId, first: u64, second: u64, contents: &Contents<'_>) -> Ordering {
        compare(self, kind, first, second, contents)
    }
}

impl<U: ContentOrder + Copy + Eq + std::hash::Hash + luminus_structures::Shareable> LocalStore
    for GrowingTerms<U>
{
    fn compare(&self, kind: TypeId, first: u64, second: u64, contents: &Contents<'_>) -> Ordering {
        compare(self, kind, first, second, contents)
    }
}

/// Two handles of `kind` of `store`, given by their words.
fn compare<S: Walked>(
    store: &S,
    kind: TypeId,
    first: u64,
    second: u64,
    contents: &Contents<'_>,
) -> Ordering {
    if kind == TypeId::of::<Term>() {
        terms(store, Term::of_word(first), Term::of_word(second), contents)
    } else if kind == TypeId::of::<Site>() {
        store.sites(Site::of_word(first), Site::of_word(second), contents)
    } else {
        unreachable!("a store of terms holds terms and sites")
    }
}

/// Two terms of `store`, from their roots.
fn terms<S: Walked>(store: &S, one: Term, other: Term, contents: &Contents<'_>) -> Ordering {
    let mut pending = vec![(one, other)];
    while let Some((one, other)) = pending.pop() {
        if one == other {
            continue;
        }
        let (first, second) = (store.form(one), store.form(other));
        let order = rank(&first)
            .cmp(&rank(&second))
            .then_with(|| data(store, first, second, contents));
        if order.is_ne() {
            return order;
        }
        let parts = |form: Form<'_, S::Unknown>| {
            let mut parts = Vec::new();
            form.parts_as(|branch| store.branch_form(branch), &mut |term, _, _| {
                parts.push(term)
            });
            parts
        };
        let (first, second) = (parts(first), parts(second));
        if let order @ (Ordering::Less | Ordering::Greater) = first.len().cmp(&second.len()) {
            return order;
        }
        pending.extend(first.into_iter().zip(second).rev());
    }
    Ordering::Equal
}

/// The place of a form in the order `Form` declares it.
fn rank<U>(form: &Form<'_, U>) -> u8 {
    match form {
        Form::Variable(_) => 0,
        Form::Mention(..) => 1,
        Form::Sort(..) => 2,
        Form::FunctionType { .. } => 3,
        Form::Function { .. } => 4,
        Form::Application { .. } => 5,
        Form::Match { .. } => 6,
        Form::Sequence { .. } => 7,
        Form::TupleType { .. } => 8,
        Form::Tuple { .. } => 9,
        Form::Projection { .. } => 10,
        Form::Field { .. } => 11,
        Form::Cut { .. } => 12,
        Form::Mend { .. } => 13,
        Form::Cast { .. } => 14,
        Form::Decided { .. } => 15,
        Form::Ap { .. } => 16,
        Form::Number { .. } => 17,
        Form::Offset { .. } => 18,
        Form::List { .. } => 19,
        Form::Array { .. } => 20,
        Form::Sized { .. } => 21,
        Form::Unknown { .. } => 22,
    }
}

/// What two forms of one rank hold besides their parts.
fn data<S: Walked>(
    store: &S,
    first: Form<'_, S::Unknown>,
    second: Form<'_, S::Unknown>,
    contents: &Contents<'_>,
) -> Ordering {
    let names = |one: Option<Name>, other: Option<Name>| {
        one.map(|name| store.text(name))
            .cmp(&other.map(|name| store.text(name)))
    };
    // A site in a term compares in the local store in force, which says
    // where the sites of the term's block are.
    let sites = |one: Option<Site>, other: Option<Site>| one.content_cmp(&other, contents);
    let kinds = |one: Kinded<S::Unknown>, other: Kinded<S::Unknown>| match (one, other) {
        (Kinded::Is(one), Kinded::Is(other)) => one.content_cmp(&other, contents),
        (Kinded::Waits(one), Kinded::Waits(other)) => store.unknowns(one, other, contents),
        (Kinded::Is(_), Kinded::Waits(_)) => Ordering::Less,
        (Kinded::Waits(_), Kinded::Is(_)) => Ordering::Greater,
    };
    let binders = |one: Binders<'_>, other: Binders<'_>| {
        one.len().cmp(&other.len()).then_with(|| {
            (0..one.len())
                .map(|index| binder(one.get(index), other.get(index), &names, contents))
                .find(|order| order.is_ne())
                .unwrap_or(Ordering::Equal)
        })
    };
    let branch_names = |one: BranchNames<'_>, other: BranchNames<'_>| {
        one.len().cmp(&other.len()).then_with(|| {
            (0..one.len())
                .map(|index| names(one.get(index), other.get(index)))
                .find(|order| order.is_ne())
                .unwrap_or(Ordering::Equal)
        })
    };
    let branch = |one: Branch, other: Branch| {
        let (one, other) = (store.branch_form(one), store.branch_form(other));
        branch_names(one.names, other.names).then(one.hypotheses.len().cmp(&other.hypotheses.len()))
    };
    let arms = |one: crate::form::Branches<'_>, other: crate::form::Branches<'_>| {
        let (one, other): (Vec<_>, Vec<_>) = (one.iter().collect(), other.iter().collect());
        one.len().cmp(&other.len()).then_with(|| {
            one.iter()
                .zip(&other)
                .map(|(&(number, one), &(other_number, other))| {
                    number.cmp(&other_number).then_with(|| branch(one, other))
                })
                .find(|order| order.is_ne())
                .unwrap_or(Ordering::Equal)
        })
    };
    let optional = |one: Option<Branch>, other: Option<Branch>| match (one, other) {
        (Some(one), Some(other)) => branch(one, other),
        (one, other) => one.is_some().cmp(&other.is_some()),
    };
    match (first, second) {
        (Form::Variable(one), Form::Variable(other)) => one.cmp(&other),
        (Form::Mention(one, one_site), Form::Mention(other, other_site)) => {
            target(one, other).then_with(|| sites(one_site, other_site))
        }
        (Form::Sort(one, one_site), Form::Sort(other, other_site)) => one
            .content_cmp(&other, contents)
            .then_with(|| sites(one_site, other_site)),
        (
            Form::FunctionType {
                kind: one_kind,
                binders: one,
                ..
            },
            Form::FunctionType {
                kind: other_kind,
                binders: other,
                ..
            },
        )
        | (
            Form::Function {
                kind: one_kind,
                binders: one,
                ..
            },
            Form::Function {
                kind: other_kind,
                binders: other,
                ..
            },
        ) => kinds(one_kind, other_kind).then_with(|| binders(one, other)),
        (
            Form::Application { arguments: one, .. },
            Form::Application {
                arguments: other, ..
            },
        )
        | (Form::Tuple { fields: one }, Form::Tuple { fields: other })
        | (Form::Mend { pieces: one, .. }, Form::Mend { pieces: other, .. })
        | (Form::List { items: one, .. }, Form::List { items: other, .. }) => {
            one.len().cmp(&other.len())
        }
        (
            Form::Match {
                motive: one_motive,
                branches: one,
                default: one_default,
                respects: one_respects,
                ..
            },
            Form::Match {
                motive: other_motive,
                branches: other,
                default: other_default,
                respects: other_respects,
                ..
            },
        ) => branch(one_motive, other_motive)
            .then_with(|| arms(one, other))
            .then_with(|| optional(one_default, other_default))
            .then_with(|| optional(one_respects, other_respects)),
        (
            Form::Sequence {
                statements: one, ..
            },
            Form::Sequence {
                statements: other, ..
            },
        ) => {
            let (one, other): (Vec<_>, Vec<_>) = (one.iter().collect(), other.iter().collect());
            one.len().cmp(&other.len()).then_with(|| {
                one.iter()
                    .zip(&other)
                    .map(|(&one, &other)| {
                        statement(
                            one,
                            other,
                            &names,
                            &branch_names,
                            &arms,
                            &optional,
                            contents,
                        )
                    })
                    .find(|order| order.is_ne())
                    .unwrap_or(Ordering::Equal)
            })
        }
        (Form::TupleType { binders: one }, Form::TupleType { binders: other }) => {
            binders(one, other)
        }
        (Form::Projection { field: one, .. }, Form::Projection { field: other, .. })
        | (Form::Field { field: one, .. }, Form::Field { field: other, .. }) => one.cmp(&other),
        (
            Form::Decided {
                locals: one_locals,
                certificate: one,
                ..
            },
            Form::Decided {
                locals: other_locals,
                certificate: other,
                ..
            },
        ) => one_locals.cmp(&other_locals).then(one.cmp(other)),
        (
            Form::Number {
                negative: one_negative,
                magnitude: one,
                ..
            },
            Form::Number {
                negative: other_negative,
                magnitude: other,
                ..
            },
        ) => one_negative.cmp(&other_negative).then(one.cmp(other)),
        (Form::Offset { by: one, .. }, Form::Offset { by: other, .. }) => one.cmp(other),
        (
            Form::Array {
                items: one,
                repeated: one_repeated,
                ..
            },
            Form::Array {
                items: other,
                repeated: other_repeated,
                ..
            },
        ) => one
            .len()
            .cmp(&other.len())
            .then(one_repeated.cmp(&other_repeated)),
        (
            Form::Unknown {
                unknown: one,
                renaming: one_renaming,
            },
            Form::Unknown {
                unknown: other,
                renaming: other_renaming,
            },
        ) => store
            .unknowns(one, other, contents)
            .then_with(|| one_renaming.iter().cmp(other_renaming.iter())),
        (Form::Cut { .. }, Form::Cut { .. })
        | (Form::Cast { .. }, Form::Cast { .. })
        | (Form::Ap { .. }, Form::Ap { .. })
        | (Form::Sized { .. }, Form::Sized { .. }) => Ordering::Equal,
        _ => unreachable!("two forms of one rank"),
    }
}

/// Two members a mention names: the block's own first, each by its place.
fn target(one: Target, other: Target) -> Ordering {
    match (one, other) {
        (Target::Own(one), Target::Own(other)) => one.index().cmp(&other.index()),
        (Target::Imported(one), Target::Imported(other)) => one.index().cmp(&other.index()),
        (Target::Own(_), Target::Imported(_)) => Ordering::Less,
        (Target::Imported(_), Target::Own(_)) => Ordering::Greater,
    }
}

/// What two binders hold besides their type and their default given.
fn binder(
    one: Binder,
    other: Binder,
    names: &dyn Fn(Option<Name>, Option<Name>) -> Ordering,
    contents: &Contents<'_>,
) -> Ordering {
    let default = |default: Default| match default {
        Default::Written => 0,
        Default::Found => 1,
        Default::Given(_) => 2,
    };
    names(one.name, other.name)
        .then_with(|| one.mark.content_cmp(&other.mark, contents))
        .then(one.constant.cmp(&other.constant))
        .then(default(one.default).cmp(&default(other.default)))
}

/// What two statements of a sequence hold besides their parts.
fn statement(
    one: SequenceStatement<'_>,
    other: SequenceStatement<'_>,
    names: &dyn Fn(Option<Name>, Option<Name>) -> Ordering,
    branch_names: &dyn Fn(BranchNames<'_>, BranchNames<'_>) -> Ordering,
    arms: &dyn Fn(crate::form::Branches<'_>, crate::form::Branches<'_>) -> Ordering,
    optional: &dyn Fn(Option<Branch>, Option<Branch>) -> Ordering,
    contents: &Contents<'_>,
) -> Ordering {
    let rank = |statement: SequenceStatement<'_>| match statement {
        SequenceStatement::Bind { .. } => 0,
        SequenceStatement::Open { .. } => 1,
        SequenceStatement::Take { .. } => 2,
        SequenceStatement::Join { .. } => 3,
    };
    let ends = |one: Ends<'_>, other: Ends<'_>| {
        let rank = |ends: Ends<'_>| match ends {
            Ends::Order(_) => 0,
            Ends::Unbounded => 1,
            Ends::Rest(_) => 2,
        };
        rank(one)
            .cmp(&rank(other))
            .then_with(|| match (one, other) {
                (Ends::Order(one), Ends::Order(other)) => one.cmp(other),
                (Ends::Rest(one), Ends::Rest(other)) => branch_names(one, other),
                _ => Ordering::Equal,
            })
    };
    rank(one)
        .cmp(&rank(other))
        .then_with(|| match (one, other) {
            (
                SequenceStatement::Bind {
                    name: one_name,
                    mark: one_mark,
                    constant: one_constant,
                    ..
                },
                SequenceStatement::Bind {
                    name: other_name,
                    mark: other_mark,
                    constant: other_constant,
                    ..
                },
            ) => names(one_name, other_name)
                .then_with(|| one_mark.content_cmp(&other_mark, contents))
                .then(one_constant.cmp(&other_constant)),
            (
                SequenceStatement::Open { names: one, .. },
                SequenceStatement::Open { names: other, .. },
            ) => branch_names(one, other),
            (
                SequenceStatement::Take {
                    constructor: one_constructor,
                    names: one_names,
                    hypotheses: one_hypotheses,
                    others: one_others,
                    default: one_default,
                    ..
                },
                SequenceStatement::Take {
                    constructor: other_constructor,
                    names: other_names,
                    hypotheses: other_hypotheses,
                    others: other_others,
                    default: other_default,
                    ..
                },
            ) => one_constructor
                .cmp(&other_constructor)
                .then_with(|| branch_names(one_names, other_names))
                .then(one_hypotheses.len().cmp(&other_hypotheses.len()))
                .then_with(|| arms(one_others, other_others))
                .then_with(|| optional(one_default, other_default)),
            (
                SequenceStatement::Join {
                    name: one_name,
                    ends: one_ends,
                    ..
                },
                SequenceStatement::Join {
                    name: other_name,
                    ends: other_ends,
                    ..
                },
            ) => names(one_name, other_name).then_with(|| ends(one_ends, other_ends)),
            _ => unreachable!("two statements of one rank"),
        })
}
