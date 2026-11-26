//! The store of terms that grows (`scratchpad/kernel-on-machine/design.md`,
//! The store of terms that grows): terms written while rules run, each
//! node kept once by its shape and pushed through `&`, as the checker's
//! store of values is. A term once written never changes.
//!
//! A node is its words in one interned slice: the head and the payload
//! of `store.rs`, then the words of its parts in the layout there, which
//! `encode.rs` writes and `store.rs` reads (`decode`). A term of this
//! store is a node and no site start: it writes each site in its node,
//! as a builder does.
//!
//! An unknown is a `U` of whoever writes the terms, kept once, its
//! node naming it by its handle: `unknown` writes a mention of it with
//! a variable where it stands for each variable of its scope (`Renaming`).
//! The kind of a function type or of a function is one it states, or an
//! unknown that stands for it (`Kinded::Waits`), kept as the unknowns of
//! mentions are.
//!
//! A write that names a variable, a variable or a mention of an
//! unknown, takes the depth it writes at, and refuses a variable past
//! it, or a depth past what a node holds (`Unwritten`): every other
//! write stands under what its parts stand under, so none goes past.
//!
//! The terms are read through `form`, as a block's are, and leave the
//! store through `write_into`: written again into a `TermBuilder`, every
//! mention of an unknown read through by the term it stands for, written
//! in its place with the variables its renaming gives. `written_through`
//! writes the same walk into the store itself, a term that mentions no
//! unknown: the walk is one, over where it writes (`Writes`).
//!
//! The terms of the store name members of the block they are written
//! for, and the store numbers what they reach beyond it as they are
//! written: the members of other blocks (`import`), and the sites of the
//! block (`levels.rs`). A site is made where a sort is written, and where
//! a mention of a member of another block whose block has levels is
//! (`sort`, `mention`), one for each place in the source written
//! (`SourcePlace`), and for each unknown told a solution at levels of its
//! own (`told_site`); a site of another block read under one is a path of
//! the two, one site for each pair (`path`). What the store states of
//! a site is its `OfSite`, as a builder's. Each import and each site is
//! numbered by the place it was first made in, counted from zero: O(1),
//! and as narrow as a node's field. That number follows the order terms
//! were written in, so a site keeps where it was made (`SiteMade`), which
//! does not, and is what an order of terms by what they hold reads. `write_into` writes each site of the
//! store as a site of the builder, numbered as each is first met
//! (`WrittenSites`), with what it states.
//!
//! Whether a term mentions an unknown, and how deep it goes, are kept
//! beside its node when it is written, from its parts
//! (`mentions_unknown`, `depth`).
//!
//! `with_parts` writes a node again over other parts, one level: what
//! the parts of a form are is `Form::parts_as`'s one table.
//!
//! Time: O(the words of a node) expected to write one, O(1) to read one
//! or whether it mentions an unknown.
//! `write_into` and `written_through`: O(the nodes written again, the
//! terms of the unknowns read through counted at each mention).
//! `unknowns`: O(the nodes that mention an unknown). Space: each distinct
//! node once.

use luminus_structures::{
    Arena, Filled, GrowingStack, Handle, Id, Interned, Map, Name, Shareable, Stacks, deeper,
};

use crate::builder::{Bound, JoinEnds, TermBuilder, Variable};
use crate::encode::{Encoded, Encoder, Ranges};
use crate::form::{
    Binder, Binders, Branch, BranchForm, Class, Default, Ends, Form, Import, Kind, Kinded, OfSite,
    Offsets, Renaming, SequenceStatement, Site, Target, Term,
};
use crate::store::{
    FIELD_LIMIT, Node, Tag, decode, decode_branch, pack_class, pack_target, range_of,
};

/// The store of terms that grows, whose unknowns are `U`.
pub struct GrowingTerms<U> {
    nodes: Interned<Kept>,
    unknowns: Interned<U>,
    names: Interned<Box<str>>,
    /// The members of other blocks its terms mention, each once, numbered
    /// by place: a mention's `Target::Imported` is that place. It grows
    /// with the terms, so a term written reaches any member a value it
    /// writes again reaches.
    imports: Interned<Imported>,
    /// What the store states of each of its sites, and where it was made,
    /// numbered by place: a site's index is its place.
    sites: Arena<(OfSite, SiteMade<U>)>,
    /// The site that is the path of a site of another block under a site
    /// of the store, once one is made for the pair.
    paths: Filled<(Site, Site), Site>,
    /// The site of the sort, and of the mention of each import, written
    /// at a place in the source, once one is made.
    written: Filled<(SourcePlace, Option<Import>), Site>,
    /// The site of the sort, and of the mention of each import, an
    /// unknown is told where its solution stands at levels of its own,
    /// once one is made.
    told: Filled<(U, Option<Import>), Site>,
}

/// A member of another block, by the address of its block.
struct Imported(std::sync::Arc<crate::Block>, crate::Member);

impl PartialEq for Imported {
    fn eq(&self, other: &Imported) -> bool {
        std::sync::Arc::ptr_eq(&self.0, &other.0) && self.1 == other.1
    }
}

impl Eq for Imported {}

impl std::hash::Hash for Imported {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::sync::Arc::as_ptr(&self.0).hash(state);
        self.1.hash(state);
    }
}

/// The words of a node before those of its parts: its head and its
/// payload.
const HEAD: usize = 2;

/// A node: its words, and whether it mentions an unknown, which its
/// words determine: it is a mention of one, or a part mentions one.
#[derive(PartialEq, Eq, Hash)]
struct Kept {
    words: Box<[u32]>,
    mentions_unknown: bool,
    /// How deep it goes (`Ranges::depth`).
    depth: u32,
}

impl<U: Copy + Eq + std::hash::Hash + Shareable> GrowingTerms<U> {
    #[must_use]
    pub fn new() -> Self {
        GrowingTerms {
            nodes: Interned::new(),
            unknowns: Interned::new(),
            names: Interned::new(),
            imports: Interned::by_place(),
            sites: Arena::by_place(),
            paths: Filled::new(),
            written: Filled::new(),
            told: Filled::new(),
        }
    }

    /// The import that names `member` of `block`, another block.
    pub fn import(&self, block: &std::sync::Arc<crate::Block>, member: crate::Member) -> Import {
        let handle = self
            .imports
            .intern(Imported(std::sync::Arc::clone(block), member));
        Import(word_of(handle) - 1)
    }

    /// The block and the member an import of this store names.
    pub fn imported(&self, import: Import) -> (&std::sync::Arc<crate::Block>, crate::Member) {
        let Imported(block, member) = self.imports.get(handle_of(import.0 + 1));
        (block, *member)
    }

    /// A new site of the block, which states `of`, made where `made` says.
    fn site(&self, of: OfSite, made: SiteMade<U>) -> Site {
        Site(Id::from_word(word_of(self.sites.push((of, made)))).expect("a handle is no zero"))
    }

    /// The site of `inner`, a site of the block mentioned at `parent`,
    /// read there: made the first time the pair is named. `mentioned` is
    /// the import of the member mentioned at `inner`, where one is.
    pub fn path(&self, parent: Site, inner: Site, mentioned: Option<Import>) -> Site {
        if let Some(site) = self.paths.get(&(parent, inner)) {
            return site;
        }
        let site = self.site(
            OfSite {
                path: Some((parent, inner)),
                mentioned,
            },
            SiteMade::Path(parent, inner),
        );
        self.paths.fill((parent, inner), site);
        site
    }

    /// The site that is the path of `inner` under `parent`, where the
    /// store names it. O(1) expected.
    #[must_use]
    pub fn path_site(&self, parent: Site, inner: Site) -> Option<Site> {
        self.paths.get(&(parent, inner))
    }

    /// What the store states of one of its sites. O(1).
    #[must_use]
    pub fn of_site(&self, site: Site) -> OfSite {
        self.sites.get(handle_of(site.0.word())).0
    }

    /// Where one of its sites was made, which names it whatever the order
    /// the sites were made in: its number does not. O(1).
    #[must_use]
    pub fn site_made(&self, site: Site) -> SiteMade<U> {
        self.sites.get(handle_of(site.0.word())).1
    }

    fn words(&self, node: Id<Node>) -> &[u32] {
        &self.nodes.get(handle_of(node.word())).words
    }

    fn node(&self, node: Id<Node>) -> Node {
        let words = self.words(node);
        Node {
            head: words[0],
            payload: words[1],
        }
    }

    /// The node of `words` after its head, kept once.
    fn keep(&self, node: Node, parts: &[u32], (mentions_unknown, depth): (bool, u32)) -> Id<Node> {
        let mut words = Vec::with_capacity(HEAD + parts.len());
        words.extend([node.head, node.payload]);
        words.extend_from_slice(parts);
        let kept = Kept {
            words: words.into(),
            mentions_unknown,
            depth,
        };
        Id::from_word(word_of(self.nodes.intern(kept))).expect("a handle is no zero")
    }

    /// A node with no part that mentions no unknown.
    fn small(&self, tag: Tag, field: u32, payload: u32) -> Term {
        Term(self.keep(new_node(tag, field, payload), &[], (false, 1)), 0)
    }

    /// The node whose words `encode` writes.
    fn encoded(&self, encode: impl FnOnce(&mut Encoder<'_, Self>) -> Encoded) -> Id<Node> {
        let mut parts = Vec::new();
        let mut encoder = Encoder {
            ranges: self,
            out: &mut parts,
            mentions_unknown: false,
            depth: 0,
        };
        let (tag, range) = encode(&mut encoder);
        let kept = (encoder.mentions_unknown, encoder.depth.saturating_add(1));
        self.keep(new_node(tag, range, 0), &parts, kept)
    }

    fn term(&self, encode: impl FnOnce(&mut Encoder<'_, Self>) -> Encoded) -> Term {
        Term(self.encoded(encode), 0)
    }

    /// The term a word stands for, as `Term::structure` gives it.
    #[must_use]
    pub fn term_of(word: u32) -> Option<Term> {
        Id::from_word(word).map(|node| Term(node, 0))
    }

    pub fn name(&self, text: &str) -> Name {
        Id::from_word(word_of(self.names.intern(text.into()))).expect("a handle is no zero")
    }

    #[must_use]
    pub fn text(&self, name: Name) -> &str {
        self.names.get(handle_of(name.word()))
    }

    // The reads.

    #[must_use]
    pub fn form(&self, term: Term) -> Form<'_, U> {
        let node = self.node(term.0);
        let words = self.words(term.0);
        if node.tag() == Tag::Unknown {
            return Form::Unknown {
                unknown: *self.unknowns.get(handle_of(node.payload)),
                renaming: Renaming::listed(&words[HEAD..]),
            };
        }
        decode(node, &words[HEAD..], Offsets::NONE, node.payload, |word| {
            *self.unknowns.get(handle_of(word))
        })
    }

    #[must_use]
    pub fn branch_form(&self, branch: Branch) -> BranchForm<'_> {
        decode_branch(&self.words(branch.0)[HEAD..], Offsets::NONE)
    }

    /// The number of enclosing binders a term can see. O(1).
    #[must_use]
    pub fn free_range(&self, term: Term) -> u32 {
        range_of(self.node(term.0))
    }

    #[must_use]
    pub fn tag(&self, term: Term) -> Tag {
        self.node(term.0).tag()
    }

    /// How deep a term goes: one more than its deepest part, one for a
    /// node of no part, a mention of an unknown among them, and a number
    /// as many more as its magnitude, up to `2^31`
    /// (`encode::magnitude_depth`): kept with its node. O(1).
    #[must_use]
    pub fn depth(&self, term: Term) -> u32 {
        Ranges::depth(self, term.0)
    }

    /// Whether a term mentions an unknown: kept with its node. O(1).
    #[must_use]
    pub fn mentions_unknown(&self, term: Term) -> bool {
        Ranges::mentions_unknown(self, term.0)
    }

    // The writes: each gives the term of its form, made where none is.

    /// The binder `index` binders out, counted from the innermost,
    /// written under `depth` binders.
    ///
    /// # Errors
    ///
    /// Where no binder is `index` binders out, or `depth` is past what a
    /// node holds.
    pub fn variable(&self, depth: u32, index: u32) -> Result<Term, Unwritten> {
        within(depth, index)?;
        Ok(self.small(Tag::Variable, index + 1, index))
    }

    /// The site of what is written at `place`: of a sort, or of the
    /// mention of `mentioned`. Made the first time, so what a rule writes
    /// is a function of what it reads, as its answer must be, and a node
    /// written again, as a constructor writes the parameters of its
    /// former, stands at the same levels.
    fn written_site(&self, place: SourcePlace, mentioned: Option<Import>) -> Site {
        if let Some(site) = self.written.get(&(place, mentioned)) {
            return site;
        }
        let site = self.site(
            OfSite {
                path: None,
                mentioned,
            },
            SiteMade::Written(place, mentioned),
        );
        self.written.fill((place, mentioned), site);
        site
    }

    /// The site of the sort, or of the mention of `mentioned`, that
    /// `unknown` is told at a level of its own: made the first time, as a
    /// site written at a place in the source is, so a solution written
    /// again stands at the same levels.
    pub fn told_site(&self, unknown: U, mentioned: Option<Import>) -> Site {
        if let Some(site) = self.told.get(&(unknown, mentioned)) {
            return site;
        }
        let site = self.site(
            OfSite {
                path: None,
                mentioned,
            },
            SiteMade::Told(unknown, mentioned),
        );
        self.told.fill((unknown, mentioned), site);
        site
    }

    /// A mention of `target` written at `place`: at a site of its own
    /// where it is a member of another block that has levels. A mention
    /// of a member of the block stands at the block's levels, and one of a
    /// block with none writes no site.
    pub fn mention(&self, target: Target, place: SourcePlace) -> Term {
        let site = match target {
            Target::Imported(import) if self.imported(import).0.has_levels() => {
                Some(self.written_site(place, Some(import)))
            }
            _ => None,
        };
        self.mention_at(target, site)
    }

    /// A mention of `target` at a site the store has made, or at none.
    pub fn mention_at(&self, target: Target, site: Option<Site>) -> Term {
        self.small(
            Tag::Mention,
            pack_target(target),
            site.map_or(0, |site| site.0.word()),
        )
    }

    /// A sort of a class written at `place`, at a site of its own.
    pub fn sort(&self, class: Option<Class>, place: SourcePlace) -> Term {
        self.sort_at(class, Some(self.written_site(place, None)))
    }

    /// A sort of a class at a site the store has made, or at the lowest
    /// level.
    pub fn sort_at(&self, class: Option<Class>, site: Option<Site>) -> Term {
        self.small(
            Tag::Sort,
            pack_class(class),
            site.map_or(0, |site| site.0.word()),
        )
    }

    /// A mention of `unknown` written under `depth` binders, with the
    /// index of a variable there for each variable of its scope,
    /// outermost first.
    ///
    /// # Errors
    ///
    /// Where an index names no binder, or `depth` is past what a node
    /// holds.
    pub fn unknown(&self, depth: u32, unknown: U, renaming: &[u32]) -> Result<Term, Unwritten> {
        let mut range = 0;
        for &index in renaming {
            within(depth, index)?;
            range = range.max(index + 1);
        }
        let handle = word_of(self.unknowns.intern(unknown));
        Ok(Term(
            self.keep(new_node(Tag::Unknown, range, handle), renaming, (true, 1)),
            0,
        ))
    }

    pub fn application(&self, function: Term, arguments: &[Term]) -> Term {
        self.term(|encoder| encoder.application(function, arguments))
    }

    /// A function type of a kind, or of an unknown that stands for one;
    /// its binders' types and defaults stand under the binders before
    /// them, and its result under all.
    pub fn function_type(
        &self,
        kind: impl Into<Kinded<U>>,
        binders: &[Binder],
        result: Term,
    ) -> Term {
        let kind = self.kind_word(kind.into());
        self.term(|encoder| {
            encoder.binding(
                Tag::FunctionType,
                kind,
                binders.iter().copied(),
                Some(result),
            )
        })
    }

    /// A function of a kind, or of an unknown that stands for one.
    pub fn function(&self, kind: impl Into<Kinded<U>>, binders: &[Binder], body: Term) -> Term {
        let kind = self.kind_word(kind.into());
        self.term(|encoder| {
            encoder.binding(Tag::Function, kind, binders.iter().copied(), Some(body))
        })
    }

    /// A kind as a node holds it: an unknown by the word of its handle.
    fn kind_word(&self, kind: Kinded<U>) -> Kinded<u32> {
        kind.with_unknown(|unknown| word_of(self.unknowns.intern(unknown)))
    }

    pub fn tuple_type(&self, binders: &[Binder]) -> Term {
        self.term(|encoder| {
            encoder.binding(
                Tag::TupleType,
                Kinded::Is(Kind::Runs),
                binders.iter().copied(),
                None,
            )
        })
    }

    pub fn tuple(&self, fields: &[Term]) -> Term {
        self.term(|encoder| encoder.tuple(fields))
    }

    pub fn number(&self, type_: Term, negative: bool, magnitude: &[u32]) -> Term {
        self.term(|encoder| encoder.number(type_, negative, magnitude))
    }

    pub fn offset(&self, type_: Term, by: &[u32], rest: Term) -> Term {
        self.term(|encoder| encoder.offset(type_, by, rest))
    }

    pub fn list(&self, type_: Term, items: &[Term]) -> Term {
        self.term(|encoder| encoder.list(type_, items))
    }

    pub fn array(&self, type_: Term, cells: Term, items: &[Term], repeated: bool) -> Term {
        self.term(|encoder| encoder.array(type_, cells, items, repeated))
    }

    pub fn sized(&self, type_: Term, cells: Term, length: Term, statement: Term) -> Term {
        self.term(|encoder| encoder.four(Tag::Sized, [type_, cells, length, statement]))
    }

    pub fn projection(&self, value: Term, field: u32) -> Term {
        self.term(|encoder| encoder.projection(value, field))
    }

    pub fn field(&self, at: Term, type_: Term, field: u32) -> Term {
        self.term(|encoder| encoder.field(at, type_, field))
    }

    pub fn cut(&self, access: Term, pieces: Term) -> Term {
        self.term(|encoder| encoder.cut(access, pieces))
    }

    pub fn mend(&self, type_: Term, shell: Term, pieces: &[Term]) -> Term {
        self.term(|encoder| encoder.mend(type_, shell, pieces))
    }

    pub fn cast(&self, from: Term, to: Term, proof: Term, value: Term) -> Term {
        self.term(|encoder| encoder.four(Tag::Cast, [from, to, proof, value]))
    }

    pub fn ap(&self, family: Term, left: Term, right: Term, proof: Term) -> Term {
        self.term(|encoder| encoder.four(Tag::Ap, [family, left, right, proof]))
    }

    /// `term` written again over `parts` in place of its own, one level,
    /// each part where `Form::parts_as` lists it: the node of a form with
    /// its parts left out, which a reader of heads keeps, written over the
    /// parts it is given. None for a `match` and a sequence, whose parts
    /// stand in branches and statements, and where `parts` is not as long
    /// as the form's. O(the parts).
    #[must_use]
    pub fn with_parts(&self, term: Term, parts: &[Term]) -> Option<Term> {
        let mut next = parts.iter().copied();
        let part = &mut || next.next();
        let written = match self.form(term) {
            Form::Variable(_) | Form::Mention(..) | Form::Sort(..) | Form::Unknown { .. } => term,
            Form::FunctionType { kind, binders, .. } => {
                let binders = binders_over(binders, part)?;
                self.function_type(kind, &binders, part()?)
            }
            Form::Function { kind, binders, .. } => {
                let binders = binders_over(binders, part)?;
                self.function(kind, &binders, part()?)
            }
            Form::TupleType { binders } => self.tuple_type(&binders_over(binders, part)?),
            Form::Application { arguments, .. } => {
                let function = part()?;
                let arguments: Option<Vec<Term>> = arguments.iter().map(|_| part()).collect();
                self.application(function, &arguments?)
            }
            Form::Tuple { fields } => {
                let fields: Option<Vec<Term>> = fields.iter().map(|_| part()).collect();
                self.tuple(&fields?)
            }
            Form::Projection { field, .. } => self.projection(part()?, field),
            Form::Field { field, .. } => self.field(part()?, part()?, field),
            Form::Cut { .. } => self.cut(part()?, part()?),
            Form::Mend { pieces, .. } => {
                let (type_, shell) = (part()?, part()?);
                let pieces: Option<Vec<Term>> = pieces.iter().map(|_| part()).collect();
                self.mend(type_, shell, &pieces?)
            }
            Form::Number {
                negative,
                magnitude,
                ..
            } => self.number(part()?, negative, magnitude),
            Form::Offset { by, .. } => self.offset(part()?, by, part()?),
            Form::List { items, .. } => {
                let type_ = part()?;
                let items: Option<Vec<Term>> = items.iter().map(|_| part()).collect();
                self.list(type_, &items?)
            }
            Form::Array {
                items, repeated, ..
            } => {
                let (type_, cells) = (part()?, part()?);
                let items: Option<Vec<Term>> = items.iter().map(|_| part()).collect();
                self.array(type_, cells, &items?, repeated)
            }
            Form::Sized { .. } => self.sized(part()?, part()?, part()?, part()?),
            Form::Cast { .. } => self.cast(part()?, part()?, part()?, part()?),
            Form::Ap { .. } => self.ap(part()?, part()?, part()?, part()?),
            Form::Decided {
                locals,
                certificate,
                ..
            } => self.decided(part()?, locals, certificate),
            Form::Match { .. } | Form::Sequence { .. } => return None,
        };
        part().is_none().then_some(written)
    }

    pub fn decided(&self, goal: Term, locals: u32, certificate: &[u32]) -> Term {
        self.term(|encoder| encoder.decided(goal, locals, certificate))
    }

    /// A sequence: `names` holds the name of each binder its statements
    /// bind, in order; each statement stands under the names before it,
    /// and the result under all.
    pub fn sequence(&self, statements: &[Bound], names: &[Option<Name>], result: Term) -> Term {
        self.term(|encoder| encoder.sequence(statements, names, result))
    }

    /// A branch whose last names are hypotheses, of the types
    /// `hypotheses`, each under the names before it.
    pub fn branch(&self, names: &[Option<Name>], hypotheses: &[Term], body: Term) -> Branch {
        Branch(
            self.encoded(|encoder| encoder.branch(names, hypotheses, body)),
            0,
        )
    }

    pub fn match_(
        &self,
        scrutinee: Term,
        motive: Branch,
        branches: &[(u32, Branch)],
        default: Option<Branch>,
        respects: Option<Branch>,
    ) -> Term {
        self.term(|encoder| encoder.match_(scrutinee, motive, branches, default, respects))
    }

    /// `term` written again into `builder` at its depth, each site of the
    /// store as the site of the builder `sites` gives it, made the first
    /// time it is met, and every mention of
    /// an unknown read through: `holes` gives the term each stands for,
    /// under its scope, and it is written in the mention's place, each
    /// variable of the scope as the variable the renaming gives; `kinds`
    /// gives the kind each unknown that stands for a kind stands for.
    ///
    /// # Errors
    ///
    /// An unknown `holes` gives no term for, or a term deeper than the
    /// stacks may grow.
    pub fn write_into(
        &self,
        (builder, sites): (&mut TermBuilder, &mut WrittenSites),
        term: Term,
        holes: &mut impl FnMut(U) -> Option<Term>,
        kinds: &mut impl FnMut(U) -> Option<Kinded<U>>,
    ) -> Result<Term, WriteError<U>> {
        let mut into = IntoBuilder {
            builder,
            sites: &mut sites.0,
        };
        self.read_through(
            &mut into,
            term,
            (holes, kinds, &mut |_| None),
            &mut |_, _, _| {},
        )
    }

    /// `term`, written under `depth` binders, written again into this
    /// store with every mention of an unknown read through, as
    /// `write_into` writes it into a builder: a term that mentions no
    /// unknown and states every kind. A join point whose function's kind
    /// is an unknown `orders` gives a list for goes down by that list.
    /// `read` is told each unknown read through, with the term written in
    /// its place and how many unknowns being read through stand around
    /// it, the innermost first: a place in the source stays beside the
    /// term, with whoever made the unknown for it.
    ///
    /// # Errors
    ///
    /// As `write_into`.
    pub fn written_through(
        &self,
        depth: u32,
        term: Term,
        holes: &mut impl FnMut(U) -> Option<Term>,
        kinds: &mut impl FnMut(U) -> Option<Kinded<U>>,
        orders: &mut dyn FnMut(U) -> Option<Vec<u32>>,
        read: &mut dyn FnMut(U, Term, u32),
    ) -> Result<Term, WriteError<U>> {
        self.read_through(
            &mut Growing { terms: self, depth },
            term,
            (holes, kinds, orders),
            read,
        )
    }

    /// The one walk of `write_into` and `written_through`, into `target`
    /// at its depth. Each level of the walk runs on a stack that grows
    /// (`deeper`).
    fn read_through<T: Writes>(
        &self,
        target: &mut T,
        term: Term,
        (holes, kinds, orders): (
            &mut impl FnMut(U) -> Option<Term>,
            &mut impl FnMut(U) -> Option<Kinded<U>>,
            &mut dyn FnMut(U) -> Option<Vec<u32>>,
        ),
        read: &mut dyn FnMut(U, Term, u32),
    ) -> Result<Term, WriteError<U>> {
        let stacks = Stacks::default();
        WritingInto {
            from: self,
            holes,
            kinds,
            orders,
            read,
            around: 0,
            scope: Scope {
                outer: target.depth(),
                levels: Vec::new(),
            },
            stack: GrowingStack::new(stacks.first, stacks),
        }
        .term(target, term)
    }

    /// The unknowns `term` mentions, and those the kinds it holds wait on,
    /// each once, in the order first met. Time: O(the nodes of `term` that
    /// mention an unknown, each once).
    pub fn unknowns(&self, term: Term) -> Vec<U> {
        let mut found: Vec<U> = Vec::new();
        let mut seen = luminus_structures::Set::new();
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            if !self.mentions_unknown(term) || !seen.insert(term.0) {
                continue;
            }
            let form = self.form(term);
            let unknown = match form {
                Form::Unknown { unknown, .. } => Some(unknown),
                Form::FunctionType {
                    kind: Kinded::Waits(unknown),
                    ..
                }
                | Form::Function {
                    kind: Kinded::Waits(unknown),
                    ..
                } => Some(unknown),
                _ => None,
            };
            if let Some(unknown) = unknown
                && !found.contains(&unknown)
            {
                found.push(unknown);
            }
            form.parts(|branch| self.branch_form(branch), &mut |part, _| {
                pending.push(part)
            });
        }
        found
    }
}

impl<U: Copy + Eq + std::hash::Hash + Shareable> GrowingTerms<U> {
    /// The unknown the kind of the function of each join point with an
    /// order that `term` writes is, each once, in the order first met; the
    /// terms its unknowns stand for are not read. Time: O(the nodes of
    /// `term` that mention an unknown, each once).
    pub fn join_kinds(&self, term: Term) -> Vec<U> {
        let mut found: Vec<U> = Vec::new();
        let mut seen = luminus_structures::Set::new();
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            if !self.mentions_unknown(term) || !seen.insert(term.0) {
                continue;
            }
            let form = self.form(term);
            if let Form::Sequence { statements, .. } = form {
                let mut cursor = statements.start();
                while let Some((statement, next)) = statements.read(cursor) {
                    cursor = next;
                    let SequenceStatement::Join {
                        value,
                        ends: Ends::Order(_),
                        ..
                    } = statement
                    else {
                        continue;
                    };
                    if let Form::Function {
                        kind: Kinded::Waits(unknown),
                        ..
                    } = self.form(value)
                        && !found.contains(&unknown)
                    {
                        found.push(unknown);
                    }
                }
            }
            form.parts(|branch| self.branch_form(branch), &mut |part, _| {
                pending.push(part)
            });
        }
        found
    }
}

impl<U: Copy + Eq + std::hash::Hash + Shareable> std::default::Default for GrowingTerms<U> {
    fn default() -> Self {
        Self::new()
    }
}

impl<U: Copy + Eq + std::hash::Hash + Shareable> Ranges for GrowingTerms<U> {
    fn free_range(&self, node: Id<Node>) -> u32 {
        range_of(self.node(node))
    }
    fn mentions_unknown(&self, node: Id<Node>) -> bool {
        self.nodes.get(handle_of(node.word())).mentions_unknown
    }
    fn depth(&self, node: Id<Node>) -> u32 {
        self.nodes.get(handle_of(node.word())).depth
    }
}

/// The word a node, an unknown or a name of the store is named by in a
/// node: the word of its handle. Its number follows the order of the
/// writes, so a word of the store is compared for equality alone, as
/// the handle is; nothing orders terms of the store.
#[expect(
    clippy::disallowed_methods,
    reason = "a node names its parts by word, compared for equality alone"
)]
fn word_of<T>(handle: Handle<T>) -> u32 {
    handle.word()
}

/// The handle a word of the store names (`word_of`).
#[expect(
    clippy::disallowed_methods,
    reason = "a node names its parts by word, compared for equality alone"
)]
fn handle_of<T>(word: u32) -> Handle<T> {
    Handle::from_word(word).expect("a word of the store names a handle")
}

/// `binders` with the type of each, and the default each is given, taken
/// from `part` in order (`GrowingTerms::with_parts`).
fn binders_over(
    binders: Binders<'_>,
    part: &mut dyn FnMut() -> Option<Term>,
) -> Option<Vec<Binder>> {
    (0..binders.len())
        .map(|index| {
            let binder = binders.get(index);
            let type_ = part()?;
            let default = match binder.default {
                Default::Given(_) => Default::Given(part()?),
                other => other,
            };
            Some(Binder {
                type_,
                default,
                ..binder
            })
        })
        .collect()
}

fn new_node(tag: Tag, field: u32, payload: u32) -> Node {
    Node::new(tag, field, payload)
        .expect("a term of the store stands under fewer binders than a node holds")
}

/// A place in the source a sort or a mention is written at, as its writer
/// numbers it: a statement, and a node of it. It keys the site written
/// there, and stays beside the terms.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, luminus_rules::ContentOrder)]
pub struct SourcePlace {
    pub statement: u32,
    pub node: u32,
}

/// Where a site of the store was made: at a place in the source, by an
/// unknown told at levels of its own, or as the path of a site of another
/// block under one of the store; each with the import whose mention it is
/// the site of, where it is one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum SiteMade<U> {
    Written(SourcePlace, Option<Import>),
    Told(U, Option<Import>),
    Path(Site, Site),
}

/// Why a variable was not written (`GrowingTerms::variable`, `unknown`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unwritten {
    /// A variable past the binders the write stands under.
    OutsideBinders,
    /// A depth past the binders a node holds.
    TooDeep,
}

/// Refuses a variable `index` binders out under `depth` binders.
fn within(depth: u32, index: u32) -> Result<(), Unwritten> {
    if depth > FIELD_LIMIT {
        return Err(Unwritten::TooDeep);
    }
    if index >= depth {
        return Err(Unwritten::OutsideBinders);
    }
    Ok(())
}

/// Where the walk of `read_through` writes: a builder, or the store that
/// grows. Each writes a node through the one `Encoder`, and closes the
/// binders a node closes.
trait Writes {
    type Ranges: Ranges;
    /// What `bind` gives, which `close` takes back.
    type Bound: Copy;
    fn depth(&self) -> u32;
    /// Opens a binder inside every binder open now.
    fn bind(&mut self) -> Self::Bound;
    /// Closes the innermost binders, `bound` in their order.
    fn close(&mut self, bound: &[Self::Bound]);
    /// A mention of the binder at `level`, counted from the outermost.
    fn at(&mut self, level: u32) -> Term;
    fn name(&mut self, text: &str) -> Name;
    fn mention(&mut self, target: Target, site: Option<Site>) -> Term;
    /// The site of the target a site of `from` is written as.
    fn site<U: Copy + Eq + std::hash::Hash + Shareable>(
        &mut self,
        from: &GrowingTerms<U>,
        site: Site,
    ) -> Site;
    /// The target that mentions `member` of `block`, another block.
    fn import(&mut self, block: &std::sync::Arc<crate::Block>, member: crate::Member) -> Target;
    /// The kind a node holds for an unknown of `from` the walk keeps, the
    /// kind it stands for not given: the store, which writes into
    /// itself, keeps it; a builder, which holds no unknown, cannot.
    fn kept_kind<U: Copy + Eq + std::hash::Hash + Shareable>(
        &mut self,
        from: &GrowingTerms<U>,
        unknown: U,
    ) -> Option<Kinded<u32>>;
    fn sort(&mut self, class: Option<Class>, site: Option<Site>) -> Term;
    /// The node whose words `encode` writes.
    fn encoded(
        &mut self,
        encode: impl FnOnce(&mut Encoder<'_, Self::Ranges>) -> Encoded,
    ) -> Id<Node>;

    // The forms, each written through `encoded` as the builder and the
    // store write it.

    fn written(&mut self, encode: impl FnOnce(&mut Encoder<'_, Self::Ranges>) -> Encoded) -> Term {
        Term(self.encoded(encode), 0)
    }
    fn binding(
        &mut self,
        tag: Tag,
        kind: Kinded<u32>,
        binders: &[(Self::Bound, Binder)],
        inside: Option<Term>,
    ) -> Term {
        let bound: Vec<Self::Bound> = binders.iter().map(|(bound, _)| *bound).collect();
        self.close(&bound);
        self.written(|encoder| {
            encoder.binding(tag, kind, binders.iter().map(|(_, binder)| *binder), inside)
        })
    }
    fn function_type(
        &mut self,
        kind: Kinded<u32>,
        binders: &[(Self::Bound, Binder)],
        result: Term,
    ) -> Term {
        self.binding(Tag::FunctionType, kind, binders, Some(result))
    }
    fn function(
        &mut self,
        kind: Kinded<u32>,
        binders: &[(Self::Bound, Binder)],
        body: Term,
    ) -> Term {
        self.binding(Tag::Function, kind, binders, Some(body))
    }
    fn tuple_type(&mut self, binders: &[(Self::Bound, Binder)]) -> Term {
        self.binding(Tag::TupleType, Kinded::Is(Kind::Runs), binders, None)
    }
    fn application(&mut self, function: Term, arguments: &[Term]) -> Term {
        self.written(|encoder| encoder.application(function, arguments))
    }
    fn tuple(&mut self, fields: &[Term]) -> Term {
        self.written(|encoder| encoder.tuple(fields))
    }
    fn projection(&mut self, value: Term, field: u32) -> Term {
        self.written(|encoder| encoder.projection(value, field))
    }
    fn branch_with(
        &mut self,
        names: &[(Self::Bound, Option<Name>)],
        hypotheses: &[Term],
        body: Term,
    ) -> Branch {
        let bound: Vec<Self::Bound> = names.iter().map(|(bound, _)| *bound).collect();
        self.close(&bound);
        let names: Vec<Option<Name>> = names.iter().map(|(_, name)| *name).collect();
        Branch(
            self.encoded(|encoder| encoder.branch(&names, hypotheses, body)),
            0,
        )
    }
    fn match_respecting(
        &mut self,
        scrutinee: Term,
        motive: Branch,
        branches: &[(u32, Branch)],
        default: Option<Branch>,
        respects: Option<Branch>,
    ) -> Term {
        self.written(|encoder| encoder.match_(scrutinee, motive, branches, default, respects))
    }
    fn sequence(
        &mut self,
        statements: &[Bound],
        names: &[(Self::Bound, Option<Name>)],
        result: Term,
    ) -> Term {
        let bound: Vec<Self::Bound> = names.iter().map(|(bound, _)| *bound).collect();
        self.close(&bound);
        let names: Vec<Option<Name>> = names.iter().map(|(_, name)| *name).collect();
        self.written(|encoder| encoder.sequence(statements, &names, result))
    }
    fn number(&mut self, type_: Term, negative: bool, magnitude: &[u32]) -> Term {
        self.written(|encoder| encoder.number(type_, negative, magnitude))
    }
    fn offset(&mut self, type_: Term, by: &[u32], rest: Term) -> Term {
        self.written(|encoder| encoder.offset(type_, by, rest))
    }
    fn list(&mut self, type_: Term, items: &[Term]) -> Term {
        self.written(|encoder| encoder.list(type_, items))
    }
    fn array(&mut self, type_: Term, cells: Term, items: &[Term], repeated: bool) -> Term {
        self.written(|encoder| encoder.array(type_, cells, items, repeated))
    }
    fn sized(&mut self, type_: Term, cells: Term, length: Term, statement: Term) -> Term {
        self.written(|encoder| encoder.four(Tag::Sized, [type_, cells, length, statement]))
    }
    fn field(&mut self, at: Term, type_: Term, field: u32) -> Term {
        self.written(|encoder| encoder.field(at, type_, field))
    }
    fn cut(&mut self, access: Term, pieces: Term) -> Term {
        self.written(|encoder| encoder.cut(access, pieces))
    }
    fn mend(&mut self, type_: Term, shell: Term, pieces: &[Term]) -> Term {
        self.written(|encoder| encoder.mend(type_, shell, pieces))
    }
    fn cast(&mut self, from: Term, to: Term, proof: Term, value: Term) -> Term {
        self.written(|encoder| encoder.four(Tag::Cast, [from, to, proof, value]))
    }
    fn ap(&mut self, family: Term, left: Term, right: Term, proof: Term) -> Term {
        self.written(|encoder| encoder.four(Tag::Ap, [family, left, right, proof]))
    }
    fn decided(&mut self, goal: Term, locals: u32, certificate: &[u32]) -> Term {
        self.written(|encoder| encoder.decided(goal, locals, certificate))
    }
}

/// The sites of a builder that the sites of a store that grows are
/// written as, each made the first time `write_into` meets it, with what
/// the store states of it: so a builder numbers the sites by their first
/// appearance, as it numbers those it makes itself.
#[derive(Default)]
pub struct WrittenSites(Map<Site, Site>);

impl WrittenSites {
    /// The site of the builder `site` of the store was written as, where
    /// it was met.
    #[must_use]
    pub fn site(&self, site: Site) -> Option<Site> {
        self.0.get(&site).copied()
    }
}

/// A builder as the walk's target, with the sites of the store it has
/// written.
struct IntoBuilder<'a> {
    builder: &'a mut TermBuilder,
    sites: &'a mut Map<Site, Site>,
}

impl Writes for IntoBuilder<'_> {
    type Ranges = luminus_structures::Table<Node>;
    type Bound = Variable;
    fn depth(&self) -> u32 {
        self.builder.depth()
    }
    fn bind(&mut self) -> Variable {
        self.builder.bind()
    }
    fn close(&mut self, bound: &[Variable]) {
        self.builder.close(bound.iter().copied());
    }
    fn at(&mut self, level: u32) -> Term {
        self.builder.at(level)
    }
    fn name(&mut self, text: &str) -> Name {
        self.builder.name(text)
    }
    fn import(&mut self, block: &std::sync::Arc<crate::Block>, member: crate::Member) -> Target {
        self.builder.import(block, member)
    }
    fn mention(&mut self, target: Target, site: Option<Site>) -> Term {
        self.builder.mention(target, site)
    }
    /// The parents a path stands under are written first, outermost
    /// first: a loop over the path, which nests nothing.
    fn kept_kind<U: Copy + Eq + std::hash::Hash + Shareable>(
        &mut self,
        _: &GrowingTerms<U>,
        _: U,
    ) -> Option<Kinded<u32>> {
        None
    }
    fn site<U: Copy + Eq + std::hash::Hash + Shareable>(
        &mut self,
        from: &GrowingTerms<U>,
        site: Site,
    ) -> Site {
        let mut unwritten = vec![site];
        while let Some(&innermost) = unwritten.last()
            && !self.sites.contains_key(&innermost)
            && let Some((parent, _)) = from.of_site(innermost).path
        {
            unwritten.push(parent);
        }
        while let Some(site) = unwritten.pop() {
            if self.sites.contains_key(&site) {
                continue;
            }
            let of = from.of_site(site);
            let written = match of.path {
                Some((parent, inner)) => self.builder.path(self.sites[&parent], inner),
                None => self.builder.site(),
            };
            if let Some(import) = of.mentioned {
                let (block, member) = from.imported(import);
                if let Target::Imported(import) = self.builder.import(block, member) {
                    self.builder.mention_read_at(written, import);
                }
            }
            self.sites.insert(site, written);
        }
        self.sites[&site]
    }
    fn sort(&mut self, class: Option<Class>, site: Option<Site>) -> Term {
        self.builder.sort(class, site)
    }
    fn encoded(
        &mut self,
        encode: impl FnOnce(&mut Encoder<'_, Self::Ranges>) -> Encoded,
    ) -> Id<Node> {
        self.builder.encoded(encode)
    }
}

/// The store that grows as the walk's target, under `depth` binders.
struct Growing<'g, U> {
    terms: &'g GrowingTerms<U>,
    depth: u32,
}

impl<U: Copy + Eq + std::hash::Hash + Shareable> Writes for Growing<'_, U> {
    type Ranges = GrowingTerms<U>;
    type Bound = ();
    fn depth(&self) -> u32 {
        self.depth
    }
    fn bind(&mut self) {
        self.depth += 1;
    }
    fn close(&mut self, bound: &[()]) {
        self.depth -= bound.len() as u32;
    }
    fn at(&mut self, level: u32) -> Term {
        self.terms
            .variable(self.depth, self.depth - 1 - level)
            .expect("a variable of the walk is under its binder")
    }
    fn name(&mut self, text: &str) -> Name {
        self.terms.name(text)
    }
    fn import(&mut self, block: &std::sync::Arc<crate::Block>, member: crate::Member) -> Target {
        Target::Imported(self.terms.import(block, member))
    }
    fn mention(&mut self, target: Target, site: Option<Site>) -> Term {
        self.terms.mention_at(target, site)
    }
    /// The store writes into itself: an unknown is its own.
    fn kept_kind<V: Copy + Eq + std::hash::Hash + Shareable>(
        &mut self,
        from: &GrowingTerms<V>,
        unknown: V,
    ) -> Option<Kinded<u32>> {
        Some(from.kind_word(Kinded::Waits(unknown)))
    }
    /// The store writes into itself: a site is its own.
    fn site<V: Copy + Eq + std::hash::Hash + Shareable>(
        &mut self,
        _: &GrowingTerms<V>,
        site: Site,
    ) -> Site {
        site
    }
    fn sort(&mut self, class: Option<Class>, site: Option<Site>) -> Term {
        self.terms.sort_at(class, site)
    }
    fn encoded(
        &mut self,
        encode: impl FnOnce(&mut Encoder<'_, Self::Ranges>) -> Encoded,
    ) -> Id<Node> {
        self.terms.encoded(encode)
    }
}

/// Binders written again, each with the variable it binds, and what
/// stands inside them.
type WrittenBinders<B> = (Vec<(B, Binder)>, Option<Term>);

/// Why a term was not written again (`GrowingTerms::write_into`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WriteError<U> {
    /// An unknown no term, or no kind, was given for.
    Untold(U),
    /// The stacks of the walk may grow no more.
    TooDeep,
}

/// A walk of `read_through`: the level of the target each variable of
/// the term in work stands for, and the stacks of the walk.
struct WritingInto<'g, U, H, K> {
    from: &'g GrowingTerms<U>,
    holes: &'g mut H,
    kinds: &'g mut K,
    /// The list a join point goes down by, by the unknown its function's
    /// kind is, where one is found after the join point was written.
    orders: &'g mut dyn FnMut(U) -> Option<Vec<u32>>,
    /// Told each unknown read through, with the term written for it and
    /// how many unknowns being read through stand around it (`around`).
    read: &'g mut dyn FnMut(U, Term, u32),
    around: u32,
    scope: Scope,
    stack: GrowingStack,
}

/// The level of the target each variable of a term stands for, by its
/// level: the `outer` first are the target's own, then `levels`.
struct Scope {
    outer: u32,
    levels: Vec<u32>,
}

impl Scope {
    fn depth(&self) -> u32 {
        self.outer + self.levels.len() as u32
    }

    /// The level of the target of the variable `index` binders out.
    fn level(&self, index: u32) -> u32 {
        let level = self.depth() - 1 - index;
        match level.checked_sub(self.outer) {
            Some(inner) => self.levels[inner as usize],
            None => level,
        }
    }
}

impl<U, H, K> WritingInto<'_, U, H, K>
where
    U: Copy + Eq + std::hash::Hash + Shareable,
    H: FnMut(U) -> Option<Term>,
    K: FnMut(U) -> Option<Kinded<U>>,
{
    /// The kind a term states, or the one its unknown stands for, or the
    /// unknown kept, where `kinds` says to keep it and the target can.
    fn kind<T: Writes>(
        &mut self,
        target: &mut T,
        kind: Kinded<U>,
    ) -> Result<Kinded<u32>, WriteError<U>> {
        match kind {
            Kinded::Is(kind) => Ok(Kinded::Is(kind)),
            Kinded::Waits(unknown) => match (self.kinds)(unknown) {
                Some(Kinded::Is(kind)) => Ok(Kinded::Is(kind)),
                Some(Kinded::Waits(kept)) => target
                    .kept_kind(self.from, kept)
                    .ok_or(WriteError::Untold(unknown)),
                None => Err(WriteError::Untold(unknown)),
            },
        }
    }

    fn name<T: Writes>(&self, builder: &mut T, name: Option<Name>) -> Option<Name> {
        name.map(|name| builder.name(self.from.text(name)))
    }

    /// The term `unknown` stands for, written in the place of a mention
    /// of it, each variable of its scope as the one `renaming` gives.
    fn unknown<T: Writes>(
        &mut self,
        builder: &mut T,
        unknown: U,
        renaming: Renaming<'_>,
    ) -> Result<Term, WriteError<U>> {
        let solution = (self.holes)(unknown).ok_or(WriteError::Untold(unknown))?;
        let levels = renaming
            .iter()
            .map(|index| self.scope.level(index))
            .collect();
        let around = std::mem::replace(&mut self.scope, Scope { outer: 0, levels });
        self.around += 1;
        let written = self.term(builder, solution);
        self.around -= 1;
        self.scope = around;
        if let Ok(written) = written {
            (self.read)(unknown, written, self.around);
        }
        written
    }

    /// An unknown told a function, applied to as many arguments as it has
    /// binders, written as what it reduces to: its body under a binding of
    /// each binder to its argument, at the binder's own type
    /// (`{ x: T = a; body }`). Written as told, it would be a function
    /// applied, whose type is checked and never inferred. None where the
    /// application is no such one.
    fn told_function_applied<T: Writes>(
        &mut self,
        builder: &mut T,
        function: Term,
        arguments: crate::form::Terms<'_>,
    ) -> Result<Option<Term>, WriteError<U>> {
        let Form::Unknown { unknown, renaming } = self.from.form(function) else {
            return Ok(None);
        };
        let Some(solution) = (self.holes)(unknown) else {
            return Ok(None);
        };
        let Form::Function { binders, body, .. } = self.from.form(solution) else {
            return Ok(None);
        };
        if binders.len() != arguments.len() {
            return Ok(None);
        }
        // The function's terms read its scope as the renaming gives it, and
        // its binders as the names bound; the arguments read where the
        // application stands.
        let levels = renaming
            .iter()
            .map(|index| self.scope.level(index))
            .collect();
        let mut inside = Scope { outer: 0, levels };
        let mut bound = Vec::with_capacity(binders.len());
        let mut written = Vec::with_capacity(binders.len());
        for index in 0..binders.len() {
            let binder = binders.get(index);
            let value = self.term(builder, arguments.get(index))?;
            let around = std::mem::replace(&mut self.scope, inside);
            let type_ = self.term(builder, binder.type_);
            inside = std::mem::replace(&mut self.scope, around);
            let name = self.name(builder, binder.name);
            let variable = builder.bind();
            inside.levels.push(builder.depth() - 1);
            bound.push((variable, name));
            written.push(Bound::Bind {
                type_: type_?,
                mark: binder.mark,
                constant: binder.constant,
                value,
            });
        }
        let around = std::mem::replace(&mut self.scope, inside);
        let result = self.term(builder, body);
        self.scope = around;
        Ok(Some(builder.sequence(&written, &bound, result?)))
    }

    /// Opens a binder in the target for the next variable of the term.
    fn bind<T: Writes>(&mut self, builder: &mut T) -> T::Bound {
        let variable = builder.bind();
        self.scope.levels.push(builder.depth() - 1);
        variable
    }

    fn terms<T: Writes>(
        &mut self,
        builder: &mut T,
        terms: impl Iterator<Item = Term>,
    ) -> Result<Vec<Term>, WriteError<U>> {
        terms.map(|term| self.term(builder, term)).collect()
    }

    /// The binders, each bound in turn, and what stands inside them.
    fn binders<T: Writes>(
        &mut self,
        builder: &mut T,
        binders: Binders<'_>,
        inside: Option<Term>,
    ) -> Result<WrittenBinders<T::Bound>, WriteError<U>> {
        let mut written = Vec::with_capacity(binders.len());
        for index in 0..binders.len() {
            let binder = binders.get(index);
            let type_ = self.term(builder, binder.type_)?;
            let default = match binder.default {
                Default::Given(default) => Default::Given(self.term(builder, default)?),
                other => other,
            };
            let name = self.name(builder, binder.name);
            written.push((
                self.bind(builder),
                Binder {
                    type_,
                    name,
                    default,
                    ..binder
                },
            ));
        }
        let inside = inside
            .map(|inside| self.term(builder, inside))
            .transpose()?;
        Ok((written, inside))
    }

    fn branch<T: Writes>(
        &mut self,
        builder: &mut T,
        branch: Branch,
    ) -> Result<Branch, WriteError<U>> {
        self.closing(|walk| {
            let BranchForm {
                names,
                hypotheses,
                body,
            } = walk.from.branch_form(branch);
            let fields = names.len() - hypotheses.len();
            let mut bound = Vec::with_capacity(names.len());
            let mut stated = Vec::with_capacity(hypotheses.len());
            for index in 0..names.len() {
                if index >= fields {
                    stated.push(walk.term(builder, hypotheses.get(index - fields))?);
                }
                let name = walk.name(builder, names.get(index));
                bound.push((walk.bind(builder), name));
            }
            let body = walk.term(builder, body)?;
            Ok(builder.branch_with(&bound, &stated, body))
        })
    }

    /// `write` run with the binders it opens closed after it: a term and a
    /// branch each close what they open, so a branch's names stand under
    /// its body alone, and not under the branches after it.
    fn closing<R>(&mut self, write: impl FnOnce(&mut Self) -> R) -> R {
        let open = self.scope.levels.len();
        let written = write(self);
        self.scope.levels.truncate(open);
        written
    }

    /// A term written again, one level of the walk.
    fn term<T: Writes>(&mut self, builder: &mut T, term: Term) -> Result<Term, WriteError<U>> {
        deeper(
            &mut (self, builder),
            |(walk, _)| &mut walk.stack,
            |(walk, builder)| walk.closing(|walk| walk.level(&mut **builder, term)),
        )
        .unwrap_or(Err(WriteError::TooDeep))
    }

    fn level<T: Writes>(&mut self, builder: &mut T, term: Term) -> Result<Term, WriteError<U>> {
        Ok(match self.from.form(term) {
            Form::Variable(index) => builder.at(self.scope.level(index)),
            Form::Mention(named, site) => {
                let named = match named {
                    Target::Imported(import) => {
                        let (block, member) = self.from.imported(import);
                        builder.import(block, member)
                    }
                    own => own,
                };
                let site = site.map(|site| builder.site(self.from, site));
                builder.mention(named, site)
            }
            Form::Sort(class, site) => {
                let site = site.map(|site| builder.site(self.from, site));
                builder.sort(class, site)
            }
            Form::Unknown { unknown, renaming } => self.unknown(builder, unknown, renaming)?,
            Form::FunctionType {
                kind,
                binders,
                result,
            } => {
                let (binders, result) = self.binders(builder, binders, Some(result))?;
                let result = result.expect("a function type has a result");
                let kind = self.kind(builder, kind)?;
                builder.function_type(kind, &binders, result)
            }
            Form::Function {
                kind,
                binders,
                body,
            } => {
                let (binders, body) = self.binders(builder, binders, Some(body))?;
                let kind = self.kind(builder, kind)?;
                builder.function(kind, &binders, body.expect("a function has a body"))
            }
            Form::TupleType { binders } => {
                let (binders, _) = self.binders(builder, binders, None)?;
                builder.tuple_type(&binders)
            }
            Form::Application {
                function,
                arguments,
            } => match self.told_function_applied(builder, function, arguments)? {
                Some(reduced) => reduced,
                None => {
                    let function = self.term(builder, function)?;
                    let arguments = self.terms(builder, arguments.iter())?;
                    builder.application(function, &arguments)
                }
            },
            Form::Tuple { fields } => {
                let fields = self.terms(builder, fields.iter())?;
                builder.tuple(&fields)
            }
            Form::Projection { value, field } => {
                let value = self.term(builder, value)?;
                builder.projection(value, field)
            }
            Form::Match {
                scrutinee,
                motive,
                branches,
                default,
                respects,
            } => {
                let scrutinee = self.term(builder, scrutinee)?;
                let motive = self.branch(builder, motive)?;
                let mut written = Vec::with_capacity(branches.len());
                for (number, branch) in branches.iter() {
                    written.push((number, self.branch(builder, branch)?));
                }
                let default = default
                    .map(|branch| self.branch(builder, branch))
                    .transpose()?;
                let respects = respects
                    .map(|branch| self.branch(builder, branch))
                    .transpose()?;
                builder.match_respecting(scrutinee, motive, &written, default, respects)
            }
            Form::Sequence { statements, result } => {
                let mut bound: Vec<(T::Bound, Option<Name>)> = Vec::new();
                let mut written = Vec::with_capacity(statements.len());
                for statement in statements.iter() {
                    written.push(self.statement(builder, statement, &mut bound)?);
                }
                let result = self.term(builder, result)?;
                builder.sequence(&written, &bound, result)
            }
            Form::Number {
                type_,
                negative,
                magnitude,
            } => {
                let type_ = self.term(builder, type_)?;
                builder.number(type_, negative, magnitude)
            }
            Form::Offset { type_, by, rest } => {
                let type_ = self.term(builder, type_)?;
                let rest = self.term(builder, rest)?;
                builder.offset(type_, by, rest)
            }
            Form::List { type_, items } => {
                let type_ = self.term(builder, type_)?;
                let items = self.terms(builder, items.iter())?;
                builder.list(type_, &items)
            }
            Form::Array {
                type_,
                cells,
                items,
                repeated,
            } => {
                let type_ = self.term(builder, type_)?;
                let cells = self.term(builder, cells)?;
                let items = self.terms(builder, items.iter())?;
                builder.array(type_, cells, &items, repeated)
            }
            Form::Sized {
                type_,
                cells,
                length,
                statement,
            } => {
                let [type_, cells, length, statement] =
                    self.four(builder, [type_, cells, length, statement])?;
                builder.sized(type_, cells, length, statement)
            }
            Form::Field { at, type_, field } => {
                let at = self.term(builder, at)?;
                let type_ = self.term(builder, type_)?;
                builder.field(at, type_, field)
            }
            Form::Cut { access, pieces } => {
                let access = self.term(builder, access)?;
                let pieces = self.term(builder, pieces)?;
                builder.cut(access, pieces)
            }
            Form::Mend {
                type_,
                shell,
                pieces,
            } => {
                let type_ = self.term(builder, type_)?;
                let shell = self.term(builder, shell)?;
                let pieces = self.terms(builder, pieces.iter())?;
                builder.mend(type_, shell, &pieces)
            }
            Form::Cast {
                from,
                to,
                proof,
                value,
            } => {
                let [from, to, proof, value] = self.four(builder, [from, to, proof, value])?;
                builder.cast(from, to, proof, value)
            }
            Form::Ap {
                family,
                left,
                right,
                proof,
            } => {
                let [family, left, right, proof] =
                    self.four(builder, [family, left, right, proof])?;
                builder.ap(family, left, right, proof)
            }
            Form::Decided {
                goal,
                locals,
                certificate,
            } => {
                let goal = self.term(builder, goal)?;
                builder.decided(goal, locals, certificate)
            }
        })
    }

    fn four<T: Writes>(
        &mut self,
        builder: &mut T,
        parts: [Term; 4],
    ) -> Result<[Term; 4], WriteError<U>> {
        let mut written = parts;
        for part in &mut written {
            *part = self.term(builder, *part)?;
        }
        Ok(written)
    }

    /// A statement of a sequence written again under the names bound
    /// before it, the names it binds bound after it and pushed to
    /// `bound`.
    fn statement<T: Writes>(
        &mut self,
        builder: &mut T,
        statement: SequenceStatement<'_>,
        bound: &mut Vec<(T::Bound, Option<Name>)>,
    ) -> Result<Bound, WriteError<U>> {
        Ok(match statement {
            SequenceStatement::Bind {
                type_,
                name,
                mark,
                constant,
                value,
            } => {
                let type_ = self.term(builder, type_)?;
                let value = self.term(builder, value)?;
                let name = self.name(builder, name);
                bound.push((self.bind(builder), name));
                Bound::Bind {
                    type_,
                    mark,
                    constant,
                    value,
                }
            }
            SequenceStatement::Open { value, names } => {
                let value = self.term(builder, value)?;
                for index in 0..names.len() {
                    let name = self.name(builder, names.get(index));
                    bound.push((self.bind(builder), name));
                }
                Bound::Open {
                    value,
                    count: names.len() as u32,
                }
            }
            SequenceStatement::Take {
                value,
                type_,
                constructor,
                names,
                hypotheses,
                others,
                default,
            } => {
                let value = self.term(builder, value)?;
                let type_ = self.term(builder, type_)?;
                let mut written = Vec::with_capacity(others.len());
                for (number, branch) in others.iter() {
                    written.push((number, self.branch(builder, branch)?));
                }
                let default = default
                    .map(|branch| self.branch(builder, branch))
                    .transpose()?;
                let fields = names.len() - hypotheses.len();
                let mut stated = Vec::with_capacity(hypotheses.len());
                for index in 0..names.len() {
                    if index >= fields {
                        stated.push(self.term(builder, hypotheses.get(index - fields))?);
                    }
                    let name = self.name(builder, names.get(index));
                    bound.push((self.bind(builder), name));
                }
                Bound::Take {
                    value,
                    type_,
                    constructor,
                    count: names.len() as u32,
                    hypotheses: stated,
                    others: written,
                    default,
                }
            }
            SequenceStatement::Join {
                type_,
                name,
                value,
                ends,
            } => {
                let type_ = self.term(builder, type_)?;
                let name = self.name(builder, name);
                bound.push((self.bind(builder), name));
                let found = match self.from.form(value) {
                    Form::Function {
                        kind: Kinded::Waits(unknown),
                        ..
                    } => (self.orders)(unknown),
                    _ => None,
                };
                let value = self.term(builder, value)?;
                let ends = match ends {
                    Ends::Order(order) => JoinEnds::Order(found.unwrap_or_else(|| order.to_vec())),
                    Ends::Unbounded => JoinEnds::Unbounded,
                    Ends::Rest(parameters) => {
                        for index in 0..parameters.len() {
                            let name = self.name(builder, parameters.get(index));
                            bound.push((self.bind(builder), name));
                        }
                        JoinEnds::Rest(parameters.len() as u32)
                    }
                };
                Bound::Join { type_, value, ends }
            }
        })
    }
}
