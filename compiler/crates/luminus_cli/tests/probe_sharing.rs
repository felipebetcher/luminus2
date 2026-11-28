//! A throwaway probe: how much more would be shared, or found again by a
//! memo, if the identity of an open subterm did not depend on where it
//! sits. It walks every frozen block a check produces and counts the
//! distinct subterms under several keys.
//!
//! - `tree`: every occurrence. `dag_now`: distinct `Term`s, as the block
//!   holds them (structure and the start of its sites).
//! - `named`: de Bruijn indices, names by text, no sites: about the
//!   structures of the block. `bare`: indices, no names, no sites.
//! - `level`: de Bruijn levels from the root of the member, no names.
//! - `shape`: free variables renamed by first occurrence in a fixed
//!   preorder, bound ones as indices (co-de Bruijn, McBride 2018; Maziarz
//!   et al. 2021). It is computed bottom-up: a node hashes each child's
//!   shape and where each free variable of the child goes, to a binder of
//!   the node or to a free slot of the node.
//! - `closed`: the shape and, for each free variable in order, the key of
//!   its binder (Blaauwbroek, Olšák, Geuvers 2024): a typed binder by the
//!   closed key of its type, a statement bound to a value by those of its
//!   type and value, a field a statement or a branch opens by the closed
//!   key of what it opens, the constructor and the field.
//!
//! A mention is keyed by the block and the member it names (pointer of
//! the `Arc<Block>` within the run), or, in the `slot` variants, by the
//! order of its first occurrence, as a free variable is.
//!
//! Keys are 128 bits: two SipHash-1-3 with independent random keys. A
//! collision merges two keys, so it can only lower a distinct count; with
//! n keys in one table its probability is about n^2 / 2^129.
//!
//! Run with
//! `LUMINUS_THREADS=4 nice -n 10 cargo test -p luminus_cli --test probe_sharing -- --nocapture`.

mod runner;

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher, Hash, Hasher, RandomState};
use std::path::PathBuf;
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Instant;

use luminus_cli::{Base, Elaborating, Sources, available_threads, check_observed};
use luminus_kernel::Limits;
use luminus_structures::Map;
use luminus_terms::{
    Block, Branch, Class, Declaration, Default as Given, Ends, Form, Kind, Kinded, Name, Read,
    SequenceStatement, Target, Term,
};

// ---------------------------------------------------------------- keys

type Key = u128;

static SEEDS: OnceLock<(RandomState, RandomState)> = OnceLock::new();

struct Hash128 {
    a: DefaultHasher,
    b: DefaultHasher,
}

impl Hash128 {
    fn new(domain: u64) -> Self {
        let (a, b) = SEEDS.get_or_init(|| (RandomState::new(), RandomState::new()));
        let mut hash = Self {
            a: a.build_hasher(),
            b: b.build_hasher(),
        };
        hash.word(domain);
        hash
    }
    fn word(&mut self, word: u64) {
        self.a.write_u64(word);
        self.b.write_u64(word);
    }
    fn key(&mut self, key: Key) {
        self.word(key as u64);
        self.word((key >> 64) as u64);
    }
    fn finish(&self) -> Key {
        (u128::from(self.a.finish()) << 64) | u128::from(self.b.finish())
    }
}

/// A hasher for keys that are already random: their low word.
#[derive(Default)]
struct Low(u64);
impl Hasher for Low {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.0 = self.0.rotate_left(8) ^ u64::from(byte);
        }
    }
    fn write_u128(&mut self, key: u128) {
        self.0 = key as u64;
    }
}
type Keys = HashSet<Key, BuildHasherDefault<Low>>;

fn plain_hash(value: impl Hash) -> u64 {
    let mut hasher = DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

// ------------------------------------------------------------- visitor

/// What a node binds for the children after it, until a `Close`.
#[derive(Clone, Copy, Debug)]
enum Binding {
    /// A binder of a stated type, in the context at the `Open`.
    Typed { type_: Term, mark: u64 },
    /// A statement that binds a name to a value of a type.
    Valued { type_: Term, value: Term, mark: u64 },
    /// The fields a statement or a branch opens of a value, which stands
    /// in the context at the `Open`.
    Fields {
        of: Term,
        role: u64,
        constructor: u32,
        count: u32,
    },
    /// A join point, by its type.
    Join { type_: Term },
    /// The parameters of a label, by the join point just opened.
    Label { count: u32 },
}

impl Binding {
    fn count(self) -> u32 {
        match self {
            Self::Typed { .. } | Self::Valued { .. } | Self::Join { .. } => 1,
            Self::Fields { count, .. } | Self::Label { count } => count,
        }
    }
    fn word(self) -> u64 {
        match self {
            Self::Typed { mark, .. } => 1 | mark << 8,
            Self::Valued { mark, .. } => 2 | mark << 8,
            Self::Fields {
                role, constructor, ..
            } => 3 | role << 8 | u64::from(constructor) << 16,
            Self::Join { .. } => 4,
            Self::Label { .. } => 5,
        }
    }
}

/// One node, flat: the words of its structure that are no child, no name
/// and no site, its names, its children in the order of `Form::parts`,
/// and what it binds around each.
#[derive(Clone, Copy, Debug)]
enum Step {
    Word(u64),
    Name(Option<Name>),
    Variable(u32),
    Mention(Target),
    Part(Term),
    Open(Binding),
    Close(u32),
}

const ROLE_MOTIVE: u64 = 1;
const ROLE_BRANCH: u64 = 2;
const ROLE_DEFAULT: u64 = 3;
const ROLE_RESPECTS: u64 = 4;
const ROLE_OPEN: u64 = 5;
const ROLE_TAKE: u64 = 6;

fn class_word(class: Option<Class>) -> u64 {
    match class {
        None => 0,
        Some(class) => 1 + class as u64,
    }
}

fn kind_word(kind: Kinded<luminus_terms::Never>) -> u64 {
    match kind {
        Kinded::Is(kind) => match kind {
            Kind::Runs => 1,
            Kind::Erased => 2,
            Kind::Tracked => 3,
            Kind::Checked => 4,
        },
        Kinded::Waits(never) => match never {},
    }
}

fn branch_steps(
    block: &Block,
    of: Term,
    role: u64,
    constructor: u32,
    branch: Branch,
    out: &mut Vec<Step>,
) {
    let form = block.branch_form(branch);
    let names = form.names.len() as u32;
    let fields = form.fields() as u32;
    out.push(Step::Word(u64::from(names)));
    out.push(Step::Word(form.hypotheses.len() as u64));
    for index in 0..form.names.len() {
        out.push(Step::Name(form.names.get(index)));
    }
    out.push(Step::Open(Binding::Fields {
        of,
        role,
        constructor,
        count: fields,
    }));
    for hypothesis in form.hypotheses.iter() {
        out.push(Step::Part(hypothesis));
        out.push(Step::Open(Binding::Typed {
            type_: hypothesis,
            mark: 0,
        }));
    }
    out.push(Step::Part(form.body));
    out.push(Step::Close(names));
}

fn binder_steps(binders: luminus_terms::Binders<'_>, out: &mut Vec<Step>) {
    out.push(Step::Word(binders.len() as u64));
    for position in 0..binders.len() {
        let binder = binders.get(position);
        let mark = class_word(binder.mark) | u64::from(binder.constant) << 4;
        let default = match binder.default {
            Given::Written => 0,
            Given::Found => 1,
            Given::Given(_) => 2,
        };
        out.push(Step::Word(mark | default << 8));
        out.push(Step::Name(binder.name));
        out.push(Step::Part(binder.type_));
        if let Given::Given(default) = binder.default {
            out.push(Step::Part(default));
        }
        out.push(Step::Open(Binding::Typed {
            type_: binder.type_,
            mark,
        }));
    }
}

/// The steps of a term: the one visitor every measure reads.
fn steps(block: &Block, term: Term, out: &mut Vec<Step>) {
    out.clear();
    match block.form(term) {
        Form::Variable(index) => {
            out.push(Step::Word(1));
            out.push(Step::Variable(index));
        }
        Form::Mention(target, site) => {
            out.push(Step::Word(2));
            out.push(Step::Mention(target));
            out.push(Step::Word(u64::from(site.is_some())));
        }
        Form::Sort(class, site) => {
            out.push(Step::Word(3));
            out.push(Step::Word(class_word(class)));
            out.push(Step::Word(u64::from(site.is_some())));
        }
        Form::FunctionType {
            kind,
            binders,
            result: inside,
        }
        | Form::Function {
            kind,
            binders,
            body: inside,
        } => {
            let function = matches!(block.form(term), Form::Function { .. });
            out.push(Step::Word(if function { 5 } else { 4 }));
            out.push(Step::Word(kind_word(kind)));
            binder_steps(binders, out);
            out.push(Step::Part(inside));
            out.push(Step::Close(binders.len() as u32));
        }
        Form::TupleType { binders } => {
            out.push(Step::Word(6));
            binder_steps(binders, out);
            out.push(Step::Close(binders.len() as u32));
        }
        Form::Application {
            function,
            arguments,
        } => {
            out.push(Step::Word(7));
            out.push(Step::Word(arguments.len() as u64));
            out.push(Step::Part(function));
            for argument in arguments.iter() {
                out.push(Step::Part(argument));
            }
        }
        Form::Match {
            scrutinee,
            motive,
            branches,
            default,
            respects,
        } => {
            out.push(Step::Word(8));
            out.push(Step::Part(scrutinee));
            branch_steps(block, scrutinee, ROLE_MOTIVE, 0, motive, out);
            out.push(Step::Word(branches.len() as u64));
            for (constructor, branch) in branches.iter() {
                out.push(Step::Word(u64::from(constructor)));
                branch_steps(block, scrutinee, ROLE_BRANCH, constructor, branch, out);
            }
            out.push(Step::Word(u64::from(default.is_some())));
            if let Some(branch) = default {
                branch_steps(block, scrutinee, ROLE_DEFAULT, 0, branch, out);
            }
            out.push(Step::Word(u64::from(respects.is_some())));
            if let Some(branch) = respects {
                branch_steps(block, scrutinee, ROLE_RESPECTS, 0, branch, out);
            }
        }
        Form::Sequence { statements, result } => {
            out.push(Step::Word(9));
            out.push(Step::Word(statements.len() as u64));
            let mut open = 0;
            for statement in statements.iter() {
                match statement {
                    SequenceStatement::Bind {
                        type_,
                        name,
                        mark,
                        constant,
                        value,
                    } => {
                        let mark = class_word(mark) | u64::from(constant) << 4;
                        out.push(Step::Word(1 | mark << 8));
                        out.push(Step::Name(name));
                        out.push(Step::Part(type_));
                        out.push(Step::Part(value));
                        out.push(Step::Open(Binding::Valued { type_, value, mark }));
                    }
                    SequenceStatement::Open { value, names } => {
                        out.push(Step::Word(2 | (names.len() as u64) << 8));
                        for index in 0..names.len() {
                            out.push(Step::Name(names.get(index)));
                        }
                        out.push(Step::Part(value));
                        out.push(Step::Open(Binding::Fields {
                            of: value,
                            role: ROLE_OPEN,
                            constructor: 0,
                            count: names.len() as u32,
                        }));
                    }
                    SequenceStatement::Join {
                        type_,
                        name,
                        value,
                        ends,
                    } => {
                        out.push(Step::Word(3));
                        match ends {
                            Ends::Order(order) => {
                                out.push(Step::Word(1 | (order.len() as u64) << 8));
                                for &position in order {
                                    out.push(Step::Word(u64::from(position)));
                                }
                            }
                            Ends::Unbounded => out.push(Step::Word(2)),
                            Ends::Rest(parameters) => {
                                out.push(Step::Word(3 | (parameters.len() as u64) << 8));
                            }
                        }
                        out.push(Step::Name(name));
                        if let Ends::Rest(parameters) = ends {
                            for index in 0..parameters.len() {
                                out.push(Step::Name(parameters.get(index)));
                            }
                        }
                        out.push(Step::Part(type_));
                        out.push(Step::Open(Binding::Join { type_ }));
                        out.push(Step::Part(value));
                        if let Ends::Rest(parameters) = ends {
                            out.push(Step::Open(Binding::Label {
                                count: parameters.len() as u32,
                            }));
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
                        let fields = (names.len() - hypotheses.len()) as u32;
                        out.push(Step::Word(4 | u64::from(constructor) << 8));
                        out.push(Step::Word(names.len() as u64));
                        out.push(Step::Word(hypotheses.len() as u64));
                        for index in 0..names.len() {
                            out.push(Step::Name(names.get(index)));
                        }
                        out.push(Step::Part(value));
                        out.push(Step::Part(type_));
                        let opening = |out: &mut Vec<Step>, parts: bool| {
                            out.push(Step::Open(Binding::Fields {
                                of: value,
                                role: ROLE_TAKE,
                                constructor,
                                count: fields,
                            }));
                            for hypothesis in hypotheses.iter() {
                                if parts {
                                    out.push(Step::Part(hypothesis));
                                }
                                out.push(Step::Open(Binding::Typed {
                                    type_: hypothesis,
                                    mark: 0,
                                }));
                            }
                        };
                        opening(out, true);
                        out.push(Step::Close(names.len() as u32));
                        out.push(Step::Word(others.len() as u64));
                        for (other, branch) in others.iter() {
                            out.push(Step::Word(u64::from(other)));
                            branch_steps(block, value, ROLE_BRANCH, other, branch, out);
                        }
                        out.push(Step::Word(u64::from(default.is_some())));
                        if let Some(branch) = default {
                            branch_steps(block, value, ROLE_DEFAULT, 0, branch, out);
                        }
                        // The names again, for the statements after.
                        opening(out, false);
                    }
                }
                open += statement.slots();
            }
            out.push(Step::Part(result));
            out.push(Step::Close(open));
        }
        Form::Tuple { fields } => {
            out.push(Step::Word(10));
            out.push(Step::Word(fields.len() as u64));
            for field in fields.iter() {
                out.push(Step::Part(field));
            }
        }
        Form::Projection { value, field } => {
            out.push(Step::Word(11));
            out.push(Step::Word(u64::from(field)));
            out.push(Step::Part(value));
        }
        Form::Primitive {
            primitive,
            type_,
            parts,
        } => {
            out.push(Step::Word(12));
            out.push(Step::Word(plain_hash(primitive)));
            out.push(Step::Word(parts.len() as u64));
            out.push(Step::Part(type_));
            for part in parts.iter() {
                out.push(Step::Part(part));
            }
        }
        Form::Cast {
            from,
            to,
            proof,
            value,
        } => {
            out.push(Step::Word(13));
            for part in [from, to, proof, value] {
                out.push(Step::Part(part));
            }
        }
        Form::Decided {
            goal,
            locals,
            certificate,
        } => {
            out.push(Step::Word(14));
            out.push(Step::Word(u64::from(locals)));
            out.push(Step::Word(certificate.len() as u64));
            for &word in certificate {
                out.push(Step::Word(u64::from(word)));
            }
            out.push(Step::Part(goal));
        }
        Form::Ap {
            family,
            left,
            right,
            proof,
        } => {
            out.push(Step::Word(15));
            for part in [family, left, right, proof] {
                out.push(Step::Part(part));
            }
        }
        Form::Number {
            type_,
            negative,
            magnitude,
        } => {
            out.push(Step::Word(16));
            out.push(Step::Word(u64::from(negative)));
            out.push(Step::Word(magnitude.len() as u64));
            for &word in magnitude {
                out.push(Step::Word(u64::from(word)));
            }
            out.push(Step::Part(type_));
        }
        Form::Offset { type_, by, rest } => {
            out.push(Step::Word(17));
            out.push(Step::Word(by.len() as u64));
            for &word in by {
                out.push(Step::Word(u64::from(word)));
            }
            out.push(Step::Part(type_));
            out.push(Step::Part(rest));
        }
        Form::List { type_, items } => {
            out.push(Step::Word(18));
            out.push(Step::Word(items.len() as u64));
            out.push(Step::Part(type_));
            for item in items.iter() {
                out.push(Step::Part(item));
            }
        }
        Form::Unknown { unknown, .. } => match unknown {},
    }
}

/// Checks that the steps give the children of `Form::parts`, each under
/// as many binders of the node.
fn check_steps(block: &Block, term: Term, steps: &[Step]) {
    let mut ours = Vec::new();
    let mut open = 0u32;
    for step in steps {
        match *step {
            Step::Part(child) => ours.push((child, open)),
            Step::Open(binding) => open += binding.count(),
            Step::Close(count) => open -= count,
            _ => {}
        }
    }
    assert_eq!(open, 0, "the steps of a node close what they open");
    let mut theirs = Vec::new();
    block
        .form(term)
        .parts(|branch| block.branch_form(branch), &mut |child, under| {
            theirs.push((child, under));
        });
    assert_eq!(ours, theirs, "the steps give the parts of the form");
}

// ------------------------------------------------------------ measures

/// A list in the order of first occurrence, with the position of each.
#[derive(Default)]
struct Ordered {
    list: Vec<u32>,
    index: HashMap<u32, u32>,
}

impl Ordered {
    fn position(&mut self, item: u32) -> u32 {
        if self.list.len() < 32 {
            if let Some(at) = self.list.iter().position(|&seen| seen == item) {
                return at as u32;
            }
        } else {
            if self.index.is_empty() {
                for (at, &seen) in self.list.iter().enumerate() {
                    self.index.insert(seen, at as u32);
                }
            }
            if let Some(&at) = self.index.get(&item) {
                return at;
            }
            self.index.insert(item, self.list.len() as u32);
        }
        self.list.push(item);
        self.list.len() as u32 - 1
    }
}

/// What a term is, wherever it sits.
struct Info {
    size: u128,
    /// The occurrences in its tree of subterms of at least 8 nodes.
    big: u128,
    has_variable: bool,
    named: Key,
    bare: Key,
    bare_slot: Key,
    shape: Key,
    shape_slot: Key,
    free: Box<[u32]>,
    mentions: Box<[u32]>,
}

const BIG: u128 = 8;

/// What the run measures across the corpus.
#[derive(Default)]
struct Global {
    /// A number for each member mentioned: its block (the address of the
    /// `Arc`) and its position.
    mention_ids: HashMap<(usize, u32), u32>,
    bare: Keys,
    bare_slot: Keys,
    shape: Keys,
    shape_slot: Keys,
    closed: Keys,
    closed_slot: Keys,
    closed_big: Keys,
    closed_slot_big: Keys,
    support: Vec<u64>,
    anomalies: u64,
}

impl Global {
    fn mention(&mut self, block: &Arc<Block>, target: Target) -> u32 {
        let key = match target {
            Target::Own(member) => (Arc::as_ptr(block) as usize, member.index() as u32),
            Target::Imported(import) => {
                let (other, member) = block.imported(import);
                (Arc::as_ptr(other) as usize, member.index() as u32)
            }
        };
        let next = self.mention_ids.len() as u32;
        *self.mention_ids.entry(key).or_insert(next)
    }
}

/// The counts of one block.
#[derive(Default, Clone, Debug)]
struct Counts {
    label: String,
    stood: bool,
    members: u64,
    tree: u128,
    big_occurrences: u128,
    dag_now: u64,
    named: u64,
    bare: u64,
    level: u64,
    shape: u64,
    closed: u64,
    closed_big: u64,
    support: Vec<u64>,
}

struct Measure<'a> {
    block: &'a Arc<Block>,
    global: &'a mut Global,
    memo: HashMap<Term, Info>,
}

fn add_support(histogram: &mut Vec<u64>, size: usize) {
    if histogram.len() <= size {
        histogram.resize(size + 1, 0);
    }
    histogram[size] += 1;
}

impl Measure<'_> {
    /// The keys of every term below `root` that wear none yet, children
    /// first, on a stack of its own.
    fn infos(&mut self, root: Term) {
        if self.memo.contains_key(&root) {
            return;
        }
        let block: &Block = self.block;
        let mut first = Vec::new();
        steps(block, root, &mut first);
        let mut stack: Vec<(Term, Vec<Step>, usize)> = vec![(root, first, 0)];
        while let Some((_, node_steps, next)) = stack.last_mut() {
            let mut child = None;
            while *next < node_steps.len() {
                let step = node_steps[*next];
                *next += 1;
                if let Step::Part(part) = step
                    && !self.memo.contains_key(&part)
                {
                    child = Some(part);
                    break;
                }
            }
            if let Some(part) = child {
                let mut part_steps = Vec::new();
                steps(block, part, &mut part_steps);
                stack.push((part, part_steps, 0));
                continue;
            }
            let (term, node_steps, _) = stack.pop().expect("a node on the stack");
            check_steps(block, term, &node_steps);
            let info = self.info(&node_steps);
            self.memo.insert(term, info);
        }
    }

    fn info(&mut self, node_steps: &[Step]) -> Info {
        let mut named = Hash128::new(1);
        let mut bare = Hash128::new(2);
        let mut bare_slot = Hash128::new(3);
        let mut shape = Hash128::new(4);
        let mut shape_slot = Hash128::new(5);
        let mut free = Ordered::default();
        let mut mentions = Ordered::default();
        let mut size: u128 = 1;
        let mut big: u128 = 0;
        let mut has_variable = false;
        let mut open = 0u32;
        let all = |word: u64,
                   named: &mut Hash128,
                   bare: &mut Hash128,
                   bare_slot: &mut Hash128,
                   shape: &mut Hash128,
                   shape_slot: &mut Hash128| {
            named.word(word);
            bare.word(word);
            bare_slot.word(word);
            shape.word(word);
            shape_slot.word(word);
        };
        for step in node_steps {
            match *step {
                Step::Word(word) => all(
                    word,
                    &mut named,
                    &mut bare,
                    &mut bare_slot,
                    &mut shape,
                    &mut shape_slot,
                ),
                Step::Name(name) => {
                    named.word(name.map_or(0, |name| plain_hash(self.block.text(name)) | 1));
                }
                Step::Variable(index) => {
                    has_variable = true;
                    free.position(index);
                    named.word(u64::from(index));
                    bare.word(u64::from(index));
                    bare_slot.word(u64::from(index));
                }
                Step::Mention(target) => {
                    let id = self.global.mention(self.block, target);
                    let slot = mentions.position(id);
                    named.word(u64::from(id));
                    bare.word(u64::from(id));
                    shape.word(u64::from(id));
                    bare_slot.word(u64::from(slot));
                    shape_slot.word(u64::from(slot));
                }
                Step::Part(child) => {
                    let info = &self.memo[&child];
                    size += info.size;
                    big += info.big;
                    has_variable |= info.has_variable;
                    all(
                        0xFFFF_0000 | u64::from(open),
                        &mut named,
                        &mut bare,
                        &mut bare_slot,
                        &mut shape,
                        &mut shape_slot,
                    );
                    named.key(info.named);
                    bare.key(info.bare);
                    bare_slot.key(info.bare_slot);
                    shape.key(info.shape);
                    shape_slot.key(info.shape_slot);
                    for &index in &info.free {
                        let wire = if index < open {
                            u64::from(index)
                        } else {
                            1 << 40 | u64::from(free.position(index - open))
                        };
                        shape.word(wire);
                        shape_slot.word(wire);
                    }
                    for &id in &info.mentions {
                        let slot = u64::from(mentions.position(id));
                        bare_slot.word(slot);
                        shape_slot.word(slot);
                    }
                }
                Step::Open(binding) => {
                    all(
                        0xEEEE_0000_0000 | binding.word(),
                        &mut named,
                        &mut bare,
                        &mut bare_slot,
                        &mut shape,
                        &mut shape_slot,
                    );
                    all(
                        u64::from(binding.count()),
                        &mut named,
                        &mut bare,
                        &mut bare_slot,
                        &mut shape,
                        &mut shape_slot,
                    );
                    open += binding.count();
                }
                Step::Close(count) => {
                    all(
                        0xDDDD_0000_0000 | u64::from(count),
                        &mut named,
                        &mut bare,
                        &mut bare_slot,
                        &mut shape,
                        &mut shape_slot,
                    );
                    open -= count;
                }
            }
        }
        if size >= BIG {
            big += 1;
        }
        Info {
            size,
            big,
            has_variable,
            named: named.finish(),
            bare: bare.finish(),
            bare_slot: bare_slot.finish(),
            shape: shape.finish(),
            shape_slot: shape_slot.finish(),
            free: free.list.into(),
            mentions: mentions.list.into(),
        }
    }

    /// The closed keys of a term in a context of binder keys, innermost
    /// last: with mentions by name, and by slot.
    fn closed(&mut self, term: Term, context: &[(Key, Key)]) -> (Key, Key) {
        let info = &self.memo[&term];
        let mut by_name = Hash128::new(6);
        let mut by_slot = Hash128::new(7);
        by_name.key(info.shape);
        by_slot.key(info.shape_slot);
        for &index in &info.free {
            let index = index as usize;
            if index < context.len() {
                let (name, slot) = context[context.len() - 1 - index];
                by_name.key(name);
                by_slot.key(slot);
            } else {
                self.global.anomalies += 1;
                by_name.word(u64::MAX);
                by_slot.word(u64::MAX);
            }
        }
        (by_name.finish(), by_slot.finish())
    }

    fn bind(&mut self, binding: Binding, context: &mut Vec<(Key, Key)>) {
        let both = |domain: u64, words: &[u64], keys: &[(Key, Key)]| {
            let mut name = Hash128::new(domain);
            let mut slot = Hash128::new(domain);
            for &word in words {
                name.word(word);
                slot.word(word);
            }
            for &(a, b) in keys {
                name.key(a);
                slot.key(b);
            }
            (name.finish(), slot.finish())
        };
        match binding {
            Binding::Typed { type_, mark } => {
                let type_ = self.closed(type_, context);
                context.push(both(10, &[mark], &[type_]));
            }
            Binding::Valued { type_, value, mark } => {
                let type_ = self.closed(type_, context);
                let value = self.closed(value, context);
                context.push(both(11, &[mark], &[type_, value]));
            }
            Binding::Fields {
                of,
                role,
                constructor,
                count,
            } => {
                let of = self.closed(of, context);
                for field in 0..count {
                    context.push(both(
                        12,
                        &[role, u64::from(constructor), u64::from(field)],
                        &[of],
                    ));
                }
            }
            Binding::Join { type_ } => {
                let type_ = self.closed(type_, context);
                context.push(both(13, &[], &[type_]));
            }
            Binding::Label { count } => {
                let join = *context.last().expect("a label follows its join point");
                for parameter in 0..count {
                    context.push(both(14, &[u64::from(parameter)], &[join]));
                }
            }
        }
    }

    /// Every closed key below a root, each subterm whose key was seen in
    /// the block left unvisited: all below it was seen too.
    fn closed_walk(&mut self, root: Term, block_keys: &mut Keys, block_big: &mut Keys) {
        enum Op {
            Visit(Term),
            Bind(Binding),
            Unbind(u32),
        }
        let block: &Block = self.block;
        let mut context: Vec<(Key, Key)> = Vec::new();
        let mut ops = vec![Op::Visit(root)];
        let mut node_steps = Vec::new();
        while let Some(op) = ops.pop() {
            match op {
                Op::Visit(term) => {
                    let (name, slot) = self.closed(term, &context);
                    if !block_keys.insert(name) {
                        continue;
                    }
                    let big = self.memo[&term].size >= BIG;
                    self.global.closed.insert(name);
                    self.global.closed_slot.insert(slot);
                    if big {
                        block_big.insert(name);
                        self.global.closed_big.insert(name);
                        self.global.closed_slot_big.insert(slot);
                    }
                    steps(block, term, &mut node_steps);
                    for step in node_steps.iter().rev() {
                        match *step {
                            Step::Part(child) => ops.push(Op::Visit(child)),
                            Step::Open(binding) => ops.push(Op::Bind(binding)),
                            Step::Close(count) => ops.push(Op::Unbind(count)),
                            _ => {}
                        }
                    }
                }
                Op::Bind(binding) => self.bind(binding, &mut context),
                Op::Unbind(count) => context.truncate(context.len() - count as usize),
            }
        }
    }

    /// The keys under de Bruijn levels of every subterm below a root,
    /// each `(term, depth)` once; a term with no variable at depth 0.
    fn level_walk(&mut self, root: Term, levels: &mut HashMap<(Term, u32), Key>, keys: &mut Keys) {
        let block: &Block = self.block;
        let depth_of = |memo: &HashMap<Term, Info>, term: Term, depth: u32| {
            if memo[&term].has_variable { depth } else { 0 }
        };
        let start = (root, 0);
        if levels.contains_key(&start) {
            return;
        }
        let mut first = Vec::new();
        steps(block, root, &mut first);
        let mut stack: Vec<(Term, u32, Vec<Step>, usize, u32)> = vec![(root, 0, first, 0, 0)];
        while let Some((_, depth, node_steps, next, open)) = stack.last_mut() {
            let mut child = None;
            while *next < node_steps.len() {
                let step = node_steps[*next];
                *next += 1;
                match step {
                    Step::Open(binding) => *open += binding.count(),
                    Step::Close(count) => *open -= count,
                    Step::Part(part) => {
                        let at = depth_of(&self.memo, part, *depth + *open);
                        if !levels.contains_key(&(part, at)) {
                            child = Some((part, at));
                            break;
                        }
                    }
                    _ => {}
                }
            }
            if let Some((part, at)) = child {
                let mut part_steps = Vec::new();
                steps(block, part, &mut part_steps);
                stack.push((part, at, part_steps, 0, 0));
                continue;
            }
            let (term, depth, node_steps, _, _) = stack.pop().expect("a node on the stack");
            let mut hash = Hash128::new(8);
            let mut open = 0u32;
            for step in &node_steps {
                match *step {
                    Step::Word(word) => hash.word(word),
                    Step::Name(_) => {}
                    Step::Variable(index) => {
                        if index < depth {
                            hash.word(u64::from(depth - 1 - index));
                        } else {
                            self.global.anomalies += 1;
                            hash.word(u64::MAX - u64::from(index - depth));
                        }
                    }
                    Step::Mention(target) => {
                        let id = self.global.mention(self.block, target);
                        hash.word(u64::from(id));
                    }
                    Step::Part(part) => {
                        let at = depth_of(&self.memo, part, depth + open);
                        hash.word(0xFFFF_0000 | u64::from(open));
                        hash.key(levels[&(part, at)]);
                    }
                    Step::Open(binding) => {
                        hash.word(0xEEEE_0000_0000 | binding.word());
                        hash.word(u64::from(binding.count()));
                        open += binding.count();
                    }
                    Step::Close(count) => {
                        hash.word(0xDDDD_0000_0000 | u64::from(count));
                        open -= count;
                    }
                }
            }
            let key = hash.finish();
            keys.insert(key);
            levels.insert((term, depth), key);
        }
    }
}

/// The roots of a block: the type of each member and the body of each
/// definition.
fn roots(block: &Block) -> Vec<Term> {
    let mut roots = Vec::new();
    for member in block.members() {
        match block.declaration(member) {
            Some(Declaration::Definition { type_, body }) => {
                roots.push(type_);
                roots.push(body);
            }
            Some(declaration) => roots.push(declaration.type_()),
            None => {}
        }
    }
    roots
}

fn measure(block: &Arc<Block>, label: String, stood: bool, global: &mut Global) -> Counts {
    let roots = roots(block);
    let mut measure = Measure {
        block,
        global,
        memo: HashMap::new(),
    };
    for &root in &roots {
        measure.infos(root);
    }
    let mut counts = Counts {
        label,
        stood,
        members: block.members().count() as u64,
        dag_now: measure.memo.len() as u64,
        ..Counts::default()
    };
    for &root in &roots {
        counts.tree += measure.memo[&root].size;
        counts.big_occurrences += measure.memo[&root].big;
    }
    let mut named = Keys::default();
    let mut bare = Keys::default();
    let mut shape = Keys::default();
    for info in measure.memo.values() {
        named.insert(info.named);
        bare.insert(info.bare);
        measure.global.bare.insert(info.bare);
        measure.global.bare_slot.insert(info.bare_slot);
        measure.global.shape_slot.insert(info.shape_slot);
        if shape.insert(info.shape) {
            add_support(&mut counts.support, info.free.len());
        }
        if measure.global.shape.insert(info.shape) {
            add_support(&mut measure.global.support, info.free.len());
        }
    }
    counts.named = named.len() as u64;
    counts.bare = bare.len() as u64;
    counts.shape = shape.len() as u64;
    let mut closed = Keys::default();
    let mut closed_big = Keys::default();
    for &root in &roots {
        measure.closed_walk(root, &mut closed, &mut closed_big);
    }
    counts.closed = closed.len() as u64;
    counts.closed_big = closed_big.len() as u64;
    let mut levels = HashMap::new();
    let mut level = Keys::default();
    for &root in &roots {
        measure.level_walk(root, &mut levels, &mut level);
    }
    counts.level = level.len() as u64;
    counts
}

// ---------------------------------------------------------- reporting

fn support_line(histogram: &[u64]) -> String {
    let total: u64 = histogram.iter().sum();
    let sum: u64 = histogram
        .iter()
        .enumerate()
        .map(|(size, count)| size as u64 * count)
        .sum();
    let max = histogram.iter().rposition(|&count| count > 0).unwrap_or(0);
    let mut seen = 0;
    let mut p99 = 0;
    for (size, &count) in histogram.iter().enumerate() {
        seen += count;
        if seen * 100 >= total * 99 {
            p99 = size;
            break;
        }
    }
    let mut p50 = 0;
    seen = 0;
    for (size, &count) in histogram.iter().enumerate() {
        seen += count;
        if seen * 2 >= total {
            p50 = size;
            break;
        }
    }
    let open = total - histogram.first().copied().unwrap_or(0);
    format!(
        "shapes {total}, closed shapes {}, support_sum {sum}, mean {:.2}, median {p50}, p99 {p99}, max {max}",
        total - open,
        sum as f64 / total.max(1) as f64
    )
}

fn header() -> String {
    format!(
        "{:>12} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}  {}",
        "tree",
        "dag_now",
        "named",
        "bare",
        "level",
        "shape",
        "closed",
        "big_occ",
        "closed>=8",
        "members",
        "block"
    )
}

fn row(counts: &Counts) -> String {
    format!(
        "{:>12} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}  {}{}",
        counts.tree,
        counts.dag_now,
        counts.named,
        counts.bare,
        counts.level,
        counts.shape,
        counts.closed,
        counts.big_occurrences,
        counts.closed_big,
        counts.members,
        counts.label,
        if counts.stood { "" } else { " (failed)" }
    )
}

fn total(all: &[Counts]) -> Counts {
    let mut sum = Counts {
        label: format!("TOTAL of {} blocks", all.len()),
        stood: true,
        ..Counts::default()
    };
    for counts in all {
        sum.members += counts.members;
        sum.tree += counts.tree;
        sum.big_occurrences += counts.big_occurrences;
        sum.dag_now += counts.dag_now;
        sum.named += counts.named;
        sum.bare += counts.bare;
        sum.level += counts.level;
        sum.shape += counts.shape;
        sum.closed += counts.closed;
        sum.closed_big += counts.closed_big;
        for (size, &count) in counts.support.iter().enumerate() {
            if sum.support.len() <= size {
                sum.support.resize(size + 1, 0);
            }
            sum.support[size] += count;
        }
    }
    sum
}

fn ratios(counts: &Counts) -> String {
    let r = |a: f64, b: u64| a / b.max(1) as f64;
    format!(
        "tree/dag_now {:.2}, dag_now/named {:.3}, named/bare {:.3}, dag_now/bare {:.3}, bare/level {:.3}, bare/shape {:.3}, shape/closed {:.3}, tree/closed {:.2}, big_occ/closed>=8 {:.2}",
        r(counts.tree as f64, counts.dag_now),
        r(counts.dag_now as f64, counts.named),
        r(counts.named as f64, counts.bare),
        r(counts.dag_now as f64, counts.bare),
        r(counts.bare as f64, counts.level),
        r(counts.bare as f64, counts.shape),
        r(counts.shape as f64, counts.closed),
        r(counts.tree as f64, counts.closed),
        r(counts.big_occurrences as f64, counts.closed_big),
    )
}

// ------------------------------------------------------------- corpus

/// The blocks a run elaborated, each once, with a label and whether it
/// stood.
#[derive(Default)]
struct Collected {
    seen: HashSet<usize>,
    blocks: Vec<(Arc<Block>, String, bool)>,
}

fn observer(collected: &Mutex<Collected>, program: String) -> impl Fn(Elaborating<'_>) + Sync + '_ {
    move |seen: Elaborating<'_>| {
        let mut held = collected.lock().expect("no probe panics");
        let module = seen.names.module_name().to_owned();
        let first = seen
            .elaborated
            .exports
            .first()
            .map_or(String::new(), |export| export.name.clone());
        let stood = seen.elaborated.stands();
        let own = seen.elaborated.block().cloned();
        for (index, block) in own
            .into_iter()
            .chain(seen.elaborated.shapes.iter().cloned())
            .enumerate()
        {
            if held.seen.insert(Arc::as_ptr(&block) as usize) {
                let label = format!(
                    "{program}:{module}.{first}{}",
                    if index > 0 { " (shape)" } else { "" }
                );
                held.blocks.push((block, label, stood || index > 0));
            }
        }
    }
}

fn run_corpus(include_tests: bool) -> Vec<(Arc<Block>, String, bool)> {
    let collected = Mutex::new(Collected::default());
    let started = Instant::now();
    let roots = [(runner::LIBRARY.to_owned(), runner::library())];
    // Every file of the library is a path of the base, so that each of
    // its modules is checked once, there, and no later run checks it
    // again.
    let mut library_files = Vec::new();
    let mut folders = vec![runner::library()];
    while let Some(folder) = folders.pop() {
        for entry in std::fs::read_dir(&folder).expect("the library").flatten() {
            let path = entry.path();
            if path.is_dir() {
                folders.push(path);
            } else if path.extension().is_some_and(|extension| extension == "lus") {
                library_files.push(path);
            }
        }
    }
    library_files.sort();
    let library = Sources::load(
        &roots,
        &library_files,
        &Map::default(),
        runner::TARGET,
        available_threads(),
    )
    .expect("the library is read");
    let (base, _) = Base::observed(
        &library,
        Limits::default(),
        None,
        Some(&observer(&collected, "library".to_owned())),
    );
    eprintln!(
        "library: {} blocks in {:.1?}",
        collected.lock().unwrap().blocks.len(),
        started.elapsed()
    );
    let examples = runner::library().join("../examples");
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&examples)
        .expect("examples")
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "lus"))
        .collect();
    paths.sort();
    for path in paths {
        let name = format!("examples/{}", path.file_name().unwrap().to_string_lossy());
        let Ok(sources) = Sources::load(
            &roots,
            std::slice::from_ref(&path),
            &Map::default(),
            runner::TARGET,
            available_threads(),
        ) else {
            eprintln!("{name}: not read");
            continue;
        };
        let _ = check_observed(&sources, &base.kernel(), &base, &observer(&collected, name));
    }
    eprintln!(
        "with examples: {} blocks in {:.1?}",
        collected.lock().unwrap().blocks.len(),
        started.elapsed()
    );
    if include_tests {
        for (name, path) in runner::programs(&[]) {
            if name.starts_with("syntax/") || !path.is_file() {
                continue;
            }
            let program = runner::Program::new(&name, &path).expect("a program of the tests");
            let Ok(sources) = program.sources(&Map::default()) else {
                continue;
            };
            let checked = runner::caught(|| {
                let _ = check_observed(
                    &sources,
                    &base.kernel(),
                    &base,
                    &observer(&collected, format!("tests/{name}")),
                );
            });
            if checked.is_err() {
                eprintln!("tests/{name}: the check panicked");
            }
        }
        eprintln!(
            "with tests: {} blocks in {:.1?}",
            collected.lock().unwrap().blocks.len(),
            started.elapsed()
        );
    }
    collected.into_inner().unwrap().blocks
}

fn report(blocks: &[(Arc<Block>, String, bool)], largest: usize) {
    let started = Instant::now();
    let mut global = Global::default();
    let mut all = Vec::new();
    for (block, label, stood) in blocks {
        all.push(measure(block, label.clone(), *stood, &mut global));
    }
    eprintln!("measured in {:.1?}", started.elapsed());
    let sum = total(&all);
    println!("{}", header());
    println!("{}", row(&sum));
    println!("ratios: {}", ratios(&sum));
    println!(
        "support over the distinct shapes of each block: {}",
        support_line(&sum.support)
    );
    let stood: Vec<Counts> = all.iter().filter(|counts| counts.stood).cloned().collect();
    let failed: Vec<Counts> = all.iter().filter(|counts| !counts.stood).cloned().collect();
    println!(
        "{}",
        row(&Counts {
            label: format!("blocks that stood: {}", stood.len()),
            ..total(&stood)
        })
    );
    println!(
        "{}",
        row(&Counts {
            label: format!("blocks that failed: {}", failed.len()),
            stood: true,
            ..total(&failed)
        })
    );
    let mut sorted = all.clone();
    sorted.sort_by_key(|counts| std::cmp::Reverse(counts.dag_now));
    println!("\nthe {largest} largest blocks by dag_now:");
    println!("{}", header());
    for counts in sorted.iter().take(largest) {
        println!("{}", row(counts));
    }
    let top = total(&sorted[..largest.min(sorted.len())]);
    println!(
        "{}",
        row(&Counts {
            label: format!("sum of the {largest} largest"),
            ..top.clone()
        })
    );
    println!("ratios of the {largest} largest: {}", ratios(&top));
    for counts in sorted.iter().take(5) {
        println!("ratios of {}: {}", counts.label, ratios(counts));
    }
    println!("\nacross the corpus, one table:");
    println!(
        "  bare: by name {} (per block summed {}), by slot {}",
        global.bare.len(),
        sum.bare,
        global.bare_slot.len()
    );
    println!(
        "  shape: by name {} (per block summed {}), by slot {}",
        global.shape.len(),
        sum.shape,
        global.shape_slot.len()
    );
    println!(
        "  closed: by name {} (per block summed {}), by slot {}",
        global.closed.len(),
        sum.closed,
        global.closed_slot.len()
    );
    println!(
        "  closed >= 8 nodes: by name {} (per block summed {}), by slot {}; occurrences {}, occurrences/distinct by name {:.2}, by slot {:.2}",
        global.closed_big.len(),
        sum.closed_big,
        global.closed_slot_big.len(),
        sum.big_occurrences,
        sum.big_occurrences as f64 / global.closed_big.len().max(1) as f64,
        sum.big_occurrences as f64 / global.closed_slot_big.len().max(1) as f64
    );
    println!(
        "  tree/closed by name {:.2}, by slot {:.2}",
        sum.tree as f64 / global.closed.len().max(1) as f64,
        sum.tree as f64 / global.closed_slot.len().max(1) as f64
    );
    println!(
        "  support over the distinct shapes of the corpus: {}",
        support_line(&global.support)
    );
    println!("  members mentioned: {}", global.mention_ids.len());
    println!(
        "  variables past the root of their member: {}",
        global.anomalies
    );
}

#[test]
fn corpus() {
    if std::env::var("PROBE_CORPUS").is_err() {
        eprintln!("set PROBE_CORPUS=1 (PROBE_TESTS=1 for the tests too) to run the corpus");
        return;
    }
    let started = Instant::now();
    let blocks = run_corpus(std::env::var("PROBE_TESTS").is_ok());
    report(&blocks, 20);
    eprintln!("the whole probe took {:.1?}", started.elapsed());
}

// --------------------------------------------------------- self-check

fn render(block: &Block, term: Term, ids: &mut Global, arc: &Arc<Block>) -> String {
    let mut node_steps = Vec::new();
    steps(block, term, &mut node_steps);
    let head = match block.form(term) {
        Form::Variable(index) => return format!("#{index}"),
        Form::Mention(target, _) => return format!("m{}", ids.mention(arc, target)),
        Form::Sort(..) => return "Sort".to_owned(),
        Form::Function { .. } => "fun",
        Form::FunctionType { .. } => "Pi",
        Form::Application { .. } => "app",
        Form::Sequence { .. } => "seq",
        Form::Match { .. } => "match",
        _ => "node",
    };
    let mut parts = Vec::new();
    for step in &node_steps {
        match *step {
            Step::Part(child) => parts.push(render(block, child, ids, arc)),
            Step::Open(binding) => parts.push(format!("+{}", binding.count())),
            _ => {}
        }
    }
    format!("{head}({})", parts.join(" "))
}

#[test]
fn self_check() {
    let text = "\
Natural = type { Zero, Successor(predecessor: Self) };

nested = function (x: Natural) -> Natural {
    first = function (y: Natural) -> Natural { x };
    second = function (y: Natural) -> Natural { x };
    closed_one = function (p: Natural, q: Natural) -> Natural { p };
    closed_two = function (p: Natural, q: Natural) -> Natural { p };
    x
};
";
    let path = std::env::temp_dir().join("probe_sharing_self_check.lus");
    std::fs::write(&path, text).expect("the program is written");
    let sources = Sources::from_texts(vec![(path.to_string_lossy().into_owned(), text.to_owned())])
        .expect("the program is read");
    let collected = Mutex::new(Collected::default());
    let base = Base::none(Limits::default(), None);
    let report_ = check_observed(
        &sources,
        &base.kernel(),
        &base,
        &observer(&collected, "self".to_owned()),
    );
    for diagnostic in report_.diagnostics() {
        eprintln!("diagnostic: {:?}", diagnostic.code);
    }
    let blocks = collected.into_inner().unwrap().blocks;
    let mut global = Global::default();
    for (block, label, _) in &blocks {
        for root in roots(block) {
            println!("{label} root: {}", render(block, root, &mut global, block));
        }
        // Every occurrence of the body, with its keys.
        let mut measure = Measure {
            block,
            global: &mut global,
            memo: HashMap::new(),
        };
        for root in roots(block) {
            measure.infos(root);
        }
        let mut levels = HashMap::new();
        let mut level_keys = Keys::default();
        for root in roots(block) {
            measure.level_walk(root, &mut levels, &mut level_keys);
        }
        let short = |key: Key| format!("{:04x}", (key >> 112) as u16);
        for root in roots(block) {
            // Every occurrence, no pruning: the walk of `closed_walk`.
            enum Op {
                Visit(Term),
                Bind(Binding),
                Unbind(u32),
            }
            let mut context: Vec<(Key, Key)> = Vec::new();
            let mut ops = vec![Op::Visit(root)];
            let mut node_steps = Vec::new();
            while let Some(op) = ops.pop() {
                match op {
                    Op::Visit(term) => {
                        let depth = context.len() as u32;
                        let (closed, _) = measure.closed(term, &context);
                        let info = &measure.memo[&term];
                        let at = if info.has_variable { depth } else { 0 };
                        let text = render(block, term, &mut Global::default(), block);
                        println!(
                            "  depth {depth:>2} term {:?} bare {} level {} shape {} closed {} free {:?}  {}",
                            term,
                            short(info.bare),
                            short(levels[&(term, at)]),
                            short(info.shape),
                            short(closed),
                            info.free,
                            text
                        );
                        steps(block, term, &mut node_steps);
                        for step in node_steps.iter().rev() {
                            match *step {
                                Step::Part(child) => ops.push(Op::Visit(child)),
                                Step::Open(binding) => ops.push(Op::Bind(binding)),
                                Step::Close(count) => ops.push(Op::Unbind(count)),
                                _ => {}
                            }
                        }
                    }
                    Op::Bind(binding) => measure.bind(binding, &mut context),
                    Op::Unbind(count) => context.truncate(context.len() - count as usize),
                }
            }
        }
    }
    report(&blocks, 5);
    let _ = std::fs::remove_file(path);
}
