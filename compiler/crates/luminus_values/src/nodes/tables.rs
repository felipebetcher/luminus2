//! The tables of the nodes (`Nodes`): one table of each kind of node,
//! the values of runs and frames, and the one value of each path,
//! mention and term in an environment. Only this module and the
//! collection under it (`collect.rs`) write them.
//!
//! Time: O(1) for each node read or made; a mark is O(1) and a take-back
//! O(what was made since). Space: the nodes made.

pub(crate) mod collect;

use super::*;

/// The nodes of the region, by table, the values of runs and frames, and
/// the one value of each path, mention and term in an environment. Only
/// this module and the collection (`collect.rs`) write them: a node is
/// made by its maker, and a field of a node that changes once it is made
/// is written by a method that says which.
pub(crate) struct Nodes {
    closures: Table<ClosureNode>,
    rigids: Table<RigidNode>,
    tuples: Table<TupleNode>,
    constructeds: Table<ConstructedNode>,
    literals: Table<LiteralNode>,
    /// The words of the magnitudes too long for their node.
    words: Vec<u32>,
    locals: Table<LocalNode>,
    neutrals: Table<NeutralNode>,
    suspensions: Table<SuspensionNode>,
    flexibles: Table<FlexibleNode>,
    casts: Table<CastNode>,
    aps: Table<ApNode>,
    rows: Table<RowNode>,
    frames: Table<FrameNode>,
    instances: Table<InstanceNode>,
    /// The instance of each path: the instance it stands under, the word
    /// of the site of the mention, and, for a mention with no site, one
    /// more than its block.
    instance_keys: Memo<(Instance, u32, u32), Instance>,
    /// The arguments of calls and the values of frames; none where a
    /// telescope has not given the value yet.
    values: Vec<Option<Value>>,
    /// The value of each member mentioned, by its mention: a member
    /// mentioned twice under one reading, at two sites or by a rule, is
    /// one value, a neutral for a definition, whose body is then opened
    /// once and held once, and a rigid for any other member, which every
    /// answer kept of it serves (`eliminate.rs`, `member`). No answer: a
    /// cell is taken back by the trail, and whether the member unfolds is
    /// read at each mention.
    mentions: Memo<(Instance, u32, Member), Value>,
    /// The one value of a term in an environment, by the instance, the
    /// term and the environment: a suspension, forced once. A term
    /// written twice in one environment, as `self(w1) + self(w1)`, is one
    /// suspension (`machine.rs`, `argument`), and so is a term a rule
    /// asks twice (`State::evaluate`). What a run made is forgotten at
    /// each collection, which moves it; no answer, so forgetting changes
    /// nothing but the work.
    suspended: Memo<(Instance, Term, Environment), Suspended>,
    /// How many times values were dropped, by a rollback or a clear: a
    /// value kept outside the region since an earlier count may name a
    /// node that is gone (`typed.rs`, `Typed`).
    dropped: u64,
}

macro_rules! read_by_handle {
    ($($handle:ident => $node:ident in $table:ident),* $(,)?) => {
        $(
            /// A node, read by its handle. O(1).
            impl std::ops::Index<$handle> for Nodes {
                type Output = $node;

                #[inline]
                fn index(&self, handle: $handle) -> &$node {
                    &self.$table[handle.0]
                }
            }
        )*
    };
}

read_by_handle!(
    Closure => ClosureNode in closures,
    Rigid => RigidNode in rigids,
    Tuple => TupleNode in tuples,
    Constructed => ConstructedNode in constructeds,
    Local => LocalNode in locals,
    Neutral => NeutralNode in neutrals,
    Suspended => SuspensionNode in suspensions,
    Flexible => FlexibleNode in flexibles,
    Cast => CastNode in casts,
    Over => RowNode in rows,
    Ap => ApNode in aps,
    Literal => LiteralNode in literals,
    Frame => FrameNode in frames,
    Instance => InstanceNode in instances,
);

/// Where each table stood at a mark (`Nodes::mark`).
pub(crate) struct NodesMark {
    lengths: [usize; 19],
}

/// What was made since a mark is released where it is taken back, and
/// the count of drops goes up. A cell written since is emptied by the
/// trail first (`cells.rs`, `Nodes::empty`).
impl luminus_structures::Part for Nodes {
    type Mark = NodesMark;

    fn mark(&mut self) -> NodesMark {
        NodesMark {
            lengths: self.lengths(),
        }
    }

    fn keep(&mut self, _: NodesMark) {}

    fn back(&mut self, mark: NodesMark) {
        self.dropped += 1;
        self.release(&mark.lengths);
    }
}

impl Nodes {
    pub(crate) fn new() -> Self {
        Self {
            closures: Table::new(),
            rigids: Table::new(),
            tuples: Table::new(),
            constructeds: Table::new(),
            literals: Table::new(),
            words: Vec::new(),
            locals: Table::new(),
            neutrals: Table::new(),
            suspensions: Table::new(),
            flexibles: Table::new(),
            casts: Table::new(),
            aps: Table::new(),
            rows: Table::new(),
            frames: Table::new(),
            instances: Table::new(),
            instance_keys: Memo::new(),
            values: Vec::new(),
            mentions: Memo::new(),
            suspended: Memo::new(),
            dropped: 0,
        }
    }

    /// Drops every node and keeps the memory.
    pub(crate) fn clear(&mut self) {
        self.dropped += 1;
        self.release(&[0; 19]);
    }

    /// The length of every table. Every field is named, so a table added
    /// is marked with the others.
    fn lengths(&self) -> [usize; 19] {
        let Self {
            closures,
            rigids,
            tuples,
            constructeds,
            literals,
            words,
            locals,
            neutrals,
            suspensions,
            flexibles,
            casts,
            aps,
            rows,
            frames,
            instances,
            instance_keys,
            values,
            mentions,
            suspended,
            dropped: _,
        } = self;
        [
            closures.len(),
            rigids.len(),
            tuples.len(),
            constructeds.len(),
            literals.len(),
            words.len(),
            locals.len(),
            neutrals.len(),
            suspensions.len(),
            flexibles.len(),
            casts.len(),
            aps.len(),
            rows.len(),
            frames.len(),
            instances.len(),
            instance_keys.len(),
            values.len(),
            mentions.len(),
            suspended.len(),
        ]
    }

    fn release(&mut self, lengths: &[usize; 19]) {
        let Self {
            closures,
            rigids,
            tuples,
            constructeds,
            literals,
            words,
            locals,
            neutrals,
            suspensions,
            flexibles,
            casts,
            aps,
            rows,
            frames,
            instances,
            instance_keys,
            values,
            mentions,
            suspended,
            dropped: _,
        } = self;
        let [
            l_closures,
            l_rigids,
            l_tuples,
            l_constructeds,
            l_literals,
            l_words,
            l_locals,
            l_neutrals,
            l_suspensions,
            l_flexibles,
            l_casts,
            l_aps,
            l_rows,
            l_frames,
            l_instances,
            l_instance_keys,
            l_values,
            l_mentions,
            l_suspended,
        ] = *lengths;
        closures.truncate(l_closures);
        rigids.truncate(l_rigids);
        tuples.truncate(l_tuples);
        constructeds.truncate(l_constructeds);
        literals.truncate(l_literals);
        words.truncate(l_words);
        locals.truncate(l_locals);
        neutrals.truncate(l_neutrals);
        suspensions.truncate(l_suspensions);
        flexibles.truncate(l_flexibles);
        casts.truncate(l_casts);
        aps.truncate(l_aps);
        rows.truncate(l_rows);
        frames.truncate(l_frames);
        instances.truncate(l_instances);
        instance_keys.truncate(l_instance_keys);
        values.truncate(l_values);
        mentions.truncate(l_mentions);
        suspended.truncate(l_suspended);
    }

    /// The bytes the nodes hold. O(1).
    pub(crate) fn bytes(&self) -> usize {
        self.closures.len() * size_of::<ClosureNode>()
            + self.rigids.len() * size_of::<RigidNode>()
            + self.tuples.len() * size_of::<TupleNode>()
            + self.constructeds.len() * size_of::<ConstructedNode>()
            + self.literals.len() * size_of::<LiteralNode>()
            + self.words.len() * size_of::<u32>()
            + self.locals.len() * size_of::<LocalNode>()
            + self.neutrals.len() * size_of::<NeutralNode>()
            + self.suspensions.len() * size_of::<SuspensionNode>()
            + self.flexibles.len() * size_of::<FlexibleNode>()
            + self.casts.len() * size_of::<CastNode>()
            + self.aps.len() * size_of::<ApNode>()
            + self.frames.len() * size_of::<FrameNode>()
            + self.values.len() * size_of::<Option<Value>>()
            + self.instances.len() * size_of::<InstanceNode>()
    }

    /// How many times values were dropped. O(1).
    #[inline]
    pub(crate) fn dropped(&self) -> u64 {
        self.dropped
    }

    /// Where the locals made so far end. O(1).
    #[inline]
    pub(crate) fn locals_made(&self) -> LocalsMade {
        LocalsMade(self.locals.len() as u32)
    }

    /// The node of a suspension where the table still holds one at its
    /// place. O(1).
    #[inline]
    pub(crate) fn still(&self, suspended: Suspended) -> Option<&SuspensionNode> {
        self.suspensions.get(suspended.0)
    }

    /// The first instance, the reading of the block in work. O(1).
    pub(crate) fn root(&mut self) -> Instance {
        Instance(self.instances.push(InstanceNode {
            source: Source(0),
            under: None,
        }))
    }

    /// The instance kept for a path. O(1) expected.
    #[inline]
    pub(crate) fn instance_of(&self, key: (Instance, u32, u32)) -> Option<Instance> {
        self.instance_keys.get(key)
    }

    /// A new instance, the one of its path. O(1) expected.
    pub(crate) fn instance(&mut self, key: (Instance, u32, u32), node: InstanceNode) -> Instance {
        let instance = Instance(self.instances.push(node));
        self.instance_keys.insert(key, instance);
        instance
    }

    /// The value of a member by its mention, where one is kept. O(1)
    /// expected.
    #[inline]
    pub(crate) fn mentioned(&self, key: (Instance, u32, Member)) -> Option<Value> {
        self.mentions.get(key)
    }

    /// Keeps the value of a member by its mention, over one kept before.
    /// O(1) expected.
    #[inline]
    pub(crate) fn mention(&mut self, key: (Instance, u32, Member), value: Value) {
        self.mentions.insert_since(key, value, usize::MAX);
    }

    /// The suspension of a term in an environment, where one is kept.
    /// O(1) expected.
    #[inline]
    pub(crate) fn kept_suspension(&self, closure: ClosureNode) -> Option<Suspended> {
        self.suspended
            .get((closure.instance, closure.term, closure.environment))
    }

    /// The one suspension of a term in an environment, made where there
    /// is none. O(1) expected.
    pub(crate) fn suspension(&mut self, closure: ClosureNode) -> Suspended {
        if let Some(suspended) = self.kept_suspension(closure) {
            return suspended;
        }
        let key = (closure.instance, closure.term, closure.environment);
        let suspended = Suspended(self.suspensions.push(SuspensionNode {
            closure,
            forced: None,
        }));
        self.suspended.insert(key, suspended);
        suspended
    }

    /// A new unknown read in an environment, not solved here.
    #[inline]
    pub(crate) fn flexible(&mut self, unknown: Unknown, environment: Environment) -> Flexible {
        Flexible(self.flexibles.push(FlexibleNode {
            unknown,
            environment,
            solved: None,
        }))
    }

    /// A rigid node, by its handle.
    #[inline]
    pub(crate) fn rigid_node(&mut self, rigid: RigidNode) -> Rigid {
        Rigid(self.rigids.push(rigid))
    }

    /// Writes the cell of a neutral: one step, or its weak head where
    /// `whole`. What the step rested on is said after (`note_step`,
    /// `note_passed`); the trail notes the cell (`Readings::write_cell`).
    #[inline]
    pub(crate) fn write_unfolded(&mut self, neutral: Neutral, value: Value, whole: bool) {
        let node = &mut self.neutrals[neutral.0];
        node.unfolded = Some(value);
        node.whole = whole;
        node.passed = false;
        node.while_refined = false;
    }

    /// Says what the step just written in a neutral's cell rested on:
    /// whether a rule that compares found it, or it read what may rest on
    /// a refinement, and whether it read a refinement in force.
    #[inline]
    pub(crate) fn note_step(&mut self, neutral: Neutral, compared: bool, while_refined: bool) {
        let node = &mut self.neutrals[neutral.0];
        node.compared = compared;
        node.while_refined = while_refined;
    }

    /// Says that the step just written in a neutral's cell went past a
    /// variable with no value (`NeutralNode::passed`).
    #[inline]
    pub(crate) fn note_passed(&mut self, neutral: Neutral) {
        self.neutrals[neutral.0].passed = true;
    }

    /// Empties the cell of a neutral for a step, which gives it back
    /// (`State::stepped`): nothing is noted.
    #[inline]
    pub(crate) fn empty_for_step(&mut self, neutral: Neutral) {
        self.neutrals[neutral.0].unfolded = None;
    }

    #[inline]
    pub(crate) fn write_forced(&mut self, suspended: Suspended, value: Value) {
        self.suspensions[suspended.0].forced = Some(value);
    }

    #[inline]
    pub(crate) fn write_solved(&mut self, flexible: Flexible, value: Value) {
        self.flexibles[flexible.0].solved = Some(value);
    }

    /// Writes the value at an index of the values: only through a run or
    /// a frame, which say where they start.
    #[inline]
    pub(crate) fn write_slot(&mut self, index: u32, value: Value) {
        self.values[index as usize] = Some(value);
    }

    /// Empties a cell a rollback takes back, where its node is still
    /// held. O(1).
    pub(crate) fn empty(&mut self, cell: Cell) {
        match cell {
            Cell::Unfolded(neutral) => {
                if let Some(node) = self.neutrals.get_mut(neutral.0) {
                    node.unfolded = None;
                    node.whole = false;
                    node.passed = false;
                    node.while_refined = false;
                }
            }
            Cell::Forced(suspended) => {
                if let Some(node) = self.suspensions.get_mut(suspended.0) {
                    node.forced = None;
                }
            }
            Cell::Solved(flexible) => {
                if let Some(node) = self.flexibles.get_mut(flexible.0) {
                    node.solved = None;
                }
            }
        }
    }

    /// A refinement defines a variable for what is checked under it.
    pub(crate) fn define(&mut self, local: Local, value: Value) {
        let node = &mut self.locals[local.0];
        debug_assert!(
            !node.known,
            "a name that keeps what is known of it is no variable"
        );
        node.value = Some(value);
        node.refined = true;
    }

    /// The refinement that defined a variable ended.
    pub(crate) fn undefine(&mut self, local: Local) {
        let node = &mut self.locals[local.0];
        node.value = None;
        node.refined = false;
    }

    /// Empties the cell of a neutral whose step went past a variable with
    /// no value, where it still holds such a step: a refinement gave a
    /// variable a value, and the step is taken again if asked.
    pub(crate) fn forget_passed(&mut self, neutral: Neutral) {
        if let Some(node) = self.neutrals.get_mut(neutral.0)
            && node.passed
        {
            node.unfolded = None;
            node.whole = false;
            node.passed = false;
        }
    }

    /// Empties the cell of a neutral that read what a refinement that
    /// ended gave: an unfolding through a variable, since evaluation opens
    /// no binding, or a value a rule computed under the refinement.
    pub(crate) fn forget_refined(&mut self, neutral: Neutral) {
        if let Some(node) = self.neutrals.get_mut(neutral.0)
            && (node.head.local().is_some() || node.while_refined)
        {
            node.unfolded = None;
            node.whole = false;
            node.while_refined = false;
        }
    }

    /// A run of `count` values, each to be given once. The values are a
    /// table indexed by 32 bits, as every table of the region is
    /// (`luminus_structures::Id`), and stop as they do past it.
    pub(crate) fn reserve(&mut self, count: usize) -> Arguments {
        let start = self.values.len();
        let end = start + count;
        let fits =
            |index: usize| u32::try_from(index).expect("a table holds fewer than 2^32 values");
        fits(end);
        self.values.resize(end, None);
        Arguments {
            start: fits(start),
            count: fits(count),
        }
    }

    /// The value at an index of the values of the region, if it was
    /// given: only through a run or a frame.
    #[inline]
    pub(crate) fn value(&self, index: u32) -> Option<Value> {
        self.values.get(index as usize).copied().flatten()
    }

    /// A frame of `count` values to give, inside an environment.
    #[inline]
    pub(crate) fn frame(&mut self, parent: Environment, count: usize) -> Frame {
        let values = self.reserve(count);
        self.frame_over(parent, values)
    }

    /// A frame over a run of values that are in the region already.
    #[inline]
    pub(crate) fn frame_over(&mut self, parent: Environment, values: Arguments) -> Frame {
        let outside = self.depth(parent);
        Frame(self.frames.push(FrameNode {
            parent,
            start: values.start,
            outside,
        }))
    }

    /// The binders whose values an environment holds. O(1).
    #[inline]
    pub(crate) fn depth(&self, environment: Environment) -> luminus_terms::Depth {
        environment
            .frame
            .map_or(luminus_terms::Depth::OUTERMOST, |frame| {
                self.frames[frame.0].outside.deeper(environment.visible)
            })
    }

    /// A new row of an equality of types. O(1).
    #[inline]
    pub(crate) fn row(&mut self, node: RowNode) -> Over {
        Over(self.rows.push(node))
    }

    /// Gives a local the value it is bound to, or none. O(1).
    #[inline]
    pub(crate) fn set_value(&mut self, local: Local, value: Option<Value>) {
        let node = &mut self.locals[local.0];
        node.value = value;
        node.known = false;
    }

    /// Keeps what is known of the fields of a name that has no value
    /// (`LocalNode::known`). O(1).
    #[inline]
    pub(crate) fn keep_known(&mut self, local: Local, known: Value) {
        let node = &mut self.locals[local.0];
        node.value = Some(known);
        node.known = true;
    }

    /// Says where a local comes from, which says how it is held. O(1).
    #[inline]
    pub(crate) fn set_origin(&mut self, local: Local, origin: Origin) {
        self.locals[local.0].origin = origin;
    }

    /// Says which binder the writer opened for a local. O(1).
    #[inline]
    pub(crate) fn set_level(&mut self, local: Local, level: luminus_terms::BinderLevel) {
        self.locals[local.0].level = Some(level);
    }

    /// A new variable of a type.
    #[inline]
    pub(crate) fn local(&mut self, type_: Value) -> Local {
        self.new_local(type_, None)
    }

    fn new_local(&mut self, type_: Value, value: Option<Value>) -> Local {
        Local(self.locals.push(LocalNode {
            type_,
            value,
            origin: Origin::Made,
            refined: false,
            known: false,
            level: None,
        }))
    }

    /// An address or a token of the checker's memory, of a type.
    pub(crate) fn allocated(&mut self, type_: Value) -> Local {
        Local(self.locals.push(LocalNode {
            type_,
            value: None,
            origin: Origin::Allocated,
            refined: false,
            known: false,
            level: None,
        }))
    }

    /// A new binding: a local of a type that has a value.
    #[inline]
    pub(crate) fn binding(&mut self, type_: Value, value: Value) -> Local {
        self.new_local(type_, Some(value))
    }

    /// A value of the type `from` seen at the type `to`: the value itself
    /// where the two types are one value of the region.
    #[inline]
    pub(crate) fn cast(&mut self, node: CastNode) -> Value {
        // A list seen as an array keeps its node, of another type than
        // its value, until a rule that compares opens it.
        if node.from == node.to && node.seen.is_none() {
            return node.value;
        }
        let cast = Cast(self.casts.push(node));
        self.neutral(Head::Cast(cast), None, None)
    }

    #[inline]
    pub(crate) fn ap(&mut self, node: ApNode) -> Value {
        let ap = Ap(self.aps.push(node));
        self.neutral(Head::Ap(ap), None, None)
    }

    /// A tuple over a run of values.
    #[inline]
    pub(crate) fn tuple(&mut self, fields: Arguments) -> Value {
        Value::tuple(Tuple(self.tuples.push(TupleNode { fields })))
    }

    #[inline]
    pub(crate) fn literal(&mut self, literal: LiteralNode) -> Value {
        Value::literal(Literal(self.literals.push(literal)))
    }

    /// The magnitude of a number written as words; none where the table
    /// of words cannot hold them, since a magnitude names its words by a
    /// start and a length of 32 bits each, and its end fits too. O(the
    /// words).
    pub(crate) fn magnitude(&mut self, words: &[u32]) -> Option<Magnitude> {
        match luminus_structures::natural::to_word(words) {
            Some(small) => Some(Magnitude::Small(small)),
            None => {
                let start = u32::try_from(self.words.len()).ok()?;
                let length = u32::try_from(words.len()).ok()?;
                start.checked_add(length)?;
                self.words.extend_from_slice(words);
                Some(Magnitude::Large { start, length })
            }
        }
    }

    /// The words of a magnitude. O(1).
    pub(crate) fn words(&self, magnitude: Magnitude) -> Words<'_> {
        match magnitude {
            Magnitude::Small(value) => {
                #[allow(clippy::cast_possible_truncation)]
                let words = [value as u32, (value >> 32) as u32];
                Words::Small(
                    words,
                    2 - words.iter().rev().take_while(|&&w| w == 0).count(),
                )
            }
            // Its end fits a word: `magnitude` makes none whose end does
            // not, and the collection slides a magnitude only down.
            Magnitude::Large { start, length } => {
                let start = start as usize;
                Words::Large(&self.words[start..start + length as usize])
            }
        }
    }

    #[inline]
    pub(crate) fn closure(&mut self, closure: ClosureNode) -> Closure {
        Closure(self.closures.push(closure))
    }

    /// Whether what a neutral of this head opens to may differ under
    /// another refinement, or once an unknown is solved or a solution
    /// rolled back: a variable a refinement defined, an unknown, and a
    /// cast, an `ap` and what a declared member gives, which rules that
    /// compare open. A cell that read one is not kept as the weak head
    /// of the neutral, by evaluation or by a collection. O(1).
    pub(crate) fn rests(&self, head: Head) -> bool {
        match head {
            Head::Local(local) => self.locals[local.0].refined,
            // A join point opens to its function in its scope, whose
            // variables a refinement may define.
            Head::Unknown(_)
            | Head::Cast(_)
            | Head::Ap(_)
            | Head::Decided(_)
            | Head::Unopened(_)
            | Head::Member(_)
            | Head::Join(..) => true,
            Head::Definition { .. } => false,
        }
    }

    /// A constructor at its arguments, which `State::member_at` and
    /// `State::constructed` alone make.
    #[inline]
    pub(crate) fn constructed(&mut self, node: ConstructedNode) -> Value {
        Value::constructed(Constructed(self.constructeds.push(node)))
    }

    #[inline]
    pub(crate) fn rigid(&mut self, rigid: RigidNode) -> Value {
        Value::rigid(Rigid(self.rigids.push(rigid)))
    }

    // tidy(decides plain): where the bit is made
    pub(crate) fn neutral(
        &mut self,
        head: Head,
        of: Option<Neutral>,
        elimination: Option<Elimination>,
    ) -> Value {
        let plain = of.is_none_or(|of| self.neutrals[of.0].plain)
            && elimination.is_none_or(Elimination::keeps_plain);
        Value::neutral(Neutral(self.neutrals.push(NeutralNode {
            head,
            of,
            elimination,
            unfolded: None,
            whole: false,
            compared: false,
            plain,
            passed: false,
            while_refined: false,
        })))
    }
}
