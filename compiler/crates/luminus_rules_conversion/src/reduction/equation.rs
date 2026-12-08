//! A declared function computed on literals by the equation of its
//! result (`language/values.md`, What the checker evaluates).
//!
//! **The rule.** A declared function has no body, and a call of it is a
//! head nothing opens (`Head::Member`). Where its result is a value and
//! an equation that names it, `(r: FixedInteger(s, w), same: P(r))`, and
//! `P(r)`, with `r` a new variable, comes to `Equal(T, number(r), n)` or
//! `Equal(T, n, number(r))`, where `number` is the number of an integer
//! of a fixed type (`natural` or `integer`, stated a `View`) and `n` is
//! a closed number, the call is `(k, p)`: `k` the integer of the type of
//! `r` whose number is `n`, where the type has one, and `p` a new
//! variable of the type `P(k)`, a proof, which nothing reads. The
//! number of an integer of a fixed type is one to one within its range,
//! so the equation names one value: the call computes to what the type
//! of the declared function already says it gives, and the rule trusts
//! nothing else of the library. Whatever the declared function is
//! called, this reads it by the shape of its type alone; the `fits` it
//! owes is a proof it was given, and a result outside the range of the
//! type leaves the call stuck.
//!
//! The arguments are read through the equation: where one is no
//! literal, `n` is not closed and the call stays as it is. So a sum, a
//! difference, a product, a quotient, a remainder and a conversion of
//! the fixed integers compute on literals. An equation that reads the
//! number modulo the size of the range of the type, as `pattern` reads
//! a signed value, names one value within the range too.
//!
//! **A field named by an equation.** A result whose first field is no
//! integer is named the same way where a later field states it: `r ==
//! v`, or one constructor around `r` and around `v` (`read` names the
//! value it gives by the content of its access). A field between `r` and
//! that equation is that field of the call, which nothing opens, so `v`
//! may name it and stays one value at every read: `freeze_bytes` names
//! its numbers as `frozen` of the bytes and of `undefined`, so a byte
//! that held a number is that number and a byte nothing defined is
//! `undefined(i)` of the call, which the checker does not know
//! (`language/values.md`, The checker's memory). Such a call computes
//! only under a projection of a field it does not leave to itself: used
//! whole, read field by field, it would come back to itself.
//!
//! **One side.** A result of two constructors of one field each, a
//! `Decision` or a checked form's `Result`, is the first side whose field
//! computes: a record whose equation names its value, or a proposition
//! the reading proves on closed numbers alone (or that computes to
//! `Unit`), its field then a new variable of the proposition. `Not(P)`
//! is proved where `P` is refuted, so on literals a decision is one side
//! or the other, with no rule of its own.
//!
//! **The lanes of a vector.** A vector is known by its lanes, as an
//! integer is by its number: `lane(v, i)` (`Known::Lane`) of a `v` that
//! is a field of a call of a declared function is what a later field of
//! the call's result states of it, `lane(v, i) == e`, or a function of
//! the index and of propositions to that, with the index given and each
//! proposition proved on closed values as `one_side` proves one
//! (`lane_value`). So `lane` of `splat`, of `insert` and of every
//! operation of `simd.lus` computes at a closed lane by the statement the
//! library declares, and a lane of a vector literal is its item. Each
//! such statement has a condition, the lane below the count or another
//! than the one written, so it is no rule of computation, which
//! conversion reads with no condition (`language/theory.md`, Rules of
//! computation): it is read here, at closed values, where each condition
//! is decided. Where two fields hold, they must give values that convert,
//! or the call stays as it is: no order of the fields shows.
//!
//! **Where it is read.** A rule that compares reads it, as a rule of
//! computation is read (`rules_of_computation.rs`): `Check::weak_head` asks it of
//! a call used whole, a rigid value, and of a value that waits on such a
//! call, through the projections and the `match` on it, and evaluation
//! alone does not. What it computes is kept in the cell of the node that
//! holds the call (`kept_value`), for as long as what it read holds, so
//! evaluation reads it at every value that holds the call from then on,
//! as it reads a definition opened once: `b * f(b)` over a `b` that waits on such a call is a product of
//! two numbers once `b` is computed, not a product by the definition, a
//! unit of the first at a time, with `b` opened again at each. A field
//! left to the call is kept nowhere, since the call would read itself
//! through it. A call at its keys and then at the rest is one call.
//!
//! **One answer for each shape.** A call computed is kept by the shape
//! of the member at its arguments as they stand (`luminus_values`,
//! `shape.rs`), with what its computation read (`answers.rs`), and every
//! call of that shape is that answer while what it read holds: a call
//! used whole, one at the bottom of a spine, and one a rule makes again,
//! as `rep` makes `layout(T)`. The answer stays true when more is known,
//! an unknown solved or a variable defined, as a step of conversion
//! does; an unknown in the arguments is its own shape, so a call over it
//! once solved is another shape, computed again. The answer goes where a
//! refinement it read ends, where the position moves and it read a
//! member of the block in work, and where an attempt given up takes back
//! what was made since. A field its equation leaves to the call is
//! that field of the call it was computed for, kept beside it, which is
//! one value with every call of its shape. So the new variables of an
//! allocation in a run of the checker are the same at every read of one
//! call, as Lean's kernel reads a term again in its caches of the weak
//! head by the term itself (`type_checker.cpp`, `whnf_core`, `whnf`).
//!
//! **A call that computes nothing** is kept so by its shape too
//! (`Uncomputed`), a waiting answer: it hangs on each unknown its reading
//! met and is not read under a refinement that came in after it, since
//! an unknown solved or a variable defined may make an argument closed.
//! Kept nowhere, every meeting of a call of that shape reads its equation
//! again, and reading the equation reads each argument as a number, whose
//! calls read theirs: a value that waits on such calls, opened at each
//! comparison that meets it, reads the whole of it again each time. A
//! call found to compute nothing where a call inside it was met inside
//! its own computation (below) is not kept so: met elsewhere, it may
//! compute.
//!
//! **A call met inside its own computation**, through the type of a
//! field that reads one left to it, `small: Bounded(found)`, is the call,
//! which nothing opens (`Comparisons::call_begins`), as GHC's black hole
//! stops a thunk that enters itself: the outer computation leaves that
//! field as it is too.
//!
//! **The externals conversion opens and does not define.** `layout(T)`
//! and `rep(T, v)` are computed by `luminus_rules_layout`, above this crate:
//! the check is made with the two functions (`Externals`), and a call of
//! either goes through its pointer, behind the answer kept for its
//! shape, so a call of a shape computed before reads no pointer.
//!
//! **A result that names no value.** Whether a result may name a value
//! is read from its head: a record, two constructors of one field each,
//! or a head that waits and may become one (`may_name`). A head that is
//! whole stays that head at any arguments, so where the result of the
//! declared type at new variables for its binders has a head that names
//! nothing, no call of the member computes by its result: `FixedInteger`
//! gives a sort, `natural` a `Natural`. The rules state so of the member
//! where its statement ends (`luminus_rules`, `statement_closes`), once
//! for the block, which keeps it (`Read::names_no_value`), and a call of
//! it is then never read through its type: a type of a declared former
//! is met at every weak head of a type.
//!
//! Time: the binders of the declared type, and the steps that read the
//! equation, once for each shape of a call while its answer holds; a call
//! of a shape computed before, O(its arguments), and so is one of a shape
//! found to compute nothing; a call of a member
//! stated to name no value, O(its arguments) for its shape and nothing
//! of its type. Stating it is the binders of the type and the weak head
//! of its result, once for each declared member. Space: the values those
//! make, and an answer for each shape.
//!
//! tidy(as_it_stands): a step of a comparison or of a decider's reading: an unknown it meets is
//! noted (`Readings::met`), and the one maker of "apart" or of a refutation answers blocked where its
//! reading met one (`different_after`, `Failure::refuted`)

use crate::enumerations::OptionForm;
use crate::layer::{Aside as _, Gives};
use crate::rules_only::AddressesForRules;
use crate::rules_only::ConstructorsForRules;
use crate::rules_only::EqualityForRules;
use crate::rules_only::KnownForRules;
use crate::rules_only::PolynomialsForRules;
use crate::rules_only::QuestionsForRules;
use crate::rules_only::ReadingsForRules;
use crate::rules_only::TelescopeForRules;
use luminus_terms::{ConstructorNumber, Declaration, Known, NumberOf, Operation};
use luminus_values::value::ValueForm;

use crate::arithmetic::numbers::Numeric;
use crate::layer::Converting;
use crate::memos::Computed;
use crate::reduction::spine::{Spine, Stepped};
use crate::value::{Arguments, Elimination, Head, LiteralNode, RigidNode, Value};
use luminus_rules_block_in_work::layer::Nesting;
use luminus_rules_block_in_work::run::Wrong;

/// How a call of an external is computed, at the member called and the
/// runs of its arguments: its value, or none where it is stuck.
///
/// # Errors
///
/// At the bound of the check, and for a value no typed term has.
pub(crate) type Computes = for<'a, 'c, 's> fn(
    &'a mut Converting<'c, 's>,
    RigidNode,
    &[Arguments],
) -> Result<Option<Value>, Wrong>;

/// The externals conversion opens and does not define: `layout(T)` and
/// `rep(T, v)`, which `luminus_rules_layout` computes over this crate's view.
/// Whoever makes a check sets them (`ConversionKept::new`).
#[derive(Clone, Copy)]
pub struct Externals {
    /// A call of `layout` (`Known::Layout`).
    pub layout: Computes,
    /// A call of `rep` (`Known::Rep`).
    pub rep: Computes,
}

/// What of `equation.rs` the layers of the rules above conversion run,
/// and whoever drives the rules cannot: `luminus_rules` does not
/// re-export it. Each method is written once, in the `impl` below.
pub trait EquationForRules<'s> {
    /// Whether a declared member of this type gives, at any arguments, a
    /// result that names no value (the top of the module): its type is
    /// no function type, or its result at new variables for its binders
    /// has a whole head that `may_name` refuses. False where the type
    /// waits.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a type no typed term has.
    fn names_no_value(&mut self, type_: Value) -> Result<bool, Wrong>;
    /// Whether a value is the number of a variable of a fixed integer
    /// type: `natural` or `integer` of it.
    fn reads_number_of(&mut self, value: Value, variable: Value) -> Result<bool, Wrong>;
}

impl<'s> EquationForRules<'s> for Converting<'_, 's> {
    fn names_no_value(&mut self, type_: Value) -> Result<bool, Wrong> {
        let head = self.weak_head(type_)?;
        if !matches!(head.blocking(), crate::value::Blocking::Whole) {
            return Ok(false);
        }
        let Some(closure) = head.as_it_stands().function_type() else {
            return Ok(true);
        };
        let mut telescope = self.telescope_of(closure)?;
        while telescope.given() < telescope.count() {
            self.bind(&mut telescope)?;
        }
        let result = self.result(&telescope)?;
        Ok(!self.may_name(result)?)
    }

    fn reads_number_of(&mut self, value: Value, variable: Value) -> Result<bool, Wrong> {
        let Some(neutral) = self
            .machine
            .force(self.writer, value)?
            .as_it_stands()
            .neutral()
        else {
            return Ok(false);
        };
        let node = self.machine.region()[neutral];
        let (None, Some(arguments), Some(rigid)) = (
            node.of(),
            node.elimination().and_then(Elimination::arguments),
            node.head().member(),
        ) else {
            return Ok(false);
        };
        let global = self.machine.region()[rigid].global();
        if !matches!(
            self.known_name(global),
            Some(Known::NumberOf {
                number: NumberOf::Natural { .. } | NumberOf::Integer { .. },
                ..
            })
        ) || arguments.count() == 0
        {
            return Ok(false);
        }
        let read = self
            .machine
            .region()
            .argument(arguments, arguments.count() - 1)
            .ok_or(Wrong::malformed())?;
        Ok(self.machine.force(self.writer, read)? == variable)
    }
}

/// The parameters of a type and its two constructors of one field each,
/// with their fields at the parameters (`sides`).
type Sides = (
    u32,
    Vec<(ConstructorNumber, crate::types::telescope::Telescope)>,
);

impl<'s> Converting<'_, 's> {
    /// A spine whose lowest node is a call of a declared function whose
    /// result names its value (`spine.rs`): the call computed. A call at
    /// its keys and then at the rest is one call: the runs of arguments
    /// that follow are taken while they are applications.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    pub(super) fn equation_step(&mut self, spine: &Spine) -> Result<Option<Stepped>, Wrong> {
        let lowest = self.machine.region()[spine.lowest()];
        let (Some(rigid), Some(elimination)) = (lowest.head().member(), lowest.elimination())
        else {
            return Ok(None);
        };
        let member = self.machine.region()[rigid];
        // A member at its arguments stands under the lowest elimination;
        // one alone is called by it.
        let (mut runs, mut below) = match (member.arguments(), elimination) {
            (Some(arguments), _) => (vec![arguments], 0),
            (None, Elimination::Apply(arguments)) => (vec![arguments], 1),
            (None, _) => return Ok(None),
        };
        loop {
            // The call: the member at its arguments, or the node that
            // applies it last.
            let call = match below {
                0 => Value::rigid(rigid),
                _ => Value::neutral(spine.nodes()[below - 1]),
            };
            if let Some(computed) = self.called_value(member, &runs, call)? {
                // A call with a field its equation leaves to it computes
                // only under a projection of another field: that field of
                // the call, opened, would be itself again, and so would
                // the call used whole, read field by field.
                let projected = spine.nodes().get(below).and_then(|node| {
                    match self.machine.region()[*node].elimination() {
                        Some(Elimination::Project(field)) => Some(field),
                        _ => None,
                    }
                });
                if self.leaves_to_call(computed) {
                    if projected.is_none_or(|field| self.left_to_call(computed, field)) {
                        return Ok(None);
                    }
                    return Ok(Some(Stepped::given(below, computed.value)));
                }
                return self.kept_value(spine, below, computed.value).map(Some);
            }
            let more = spine
                .nodes()
                .get(below)
                .and_then(|node| self.machine.region()[*node].elimination());
            match more {
                Some(Elimination::Apply(more)) => {
                    runs.push(more);
                    below += 1;
                }
                _ => return Ok(None),
            }
        }
    }

    /// The value a call computed to, kept in the cell of the node that
    /// holds the call, or of the lowest node, eliminated by it, where the
    /// call is the member at its arguments, which has no cell: evaluation
    /// then reads it at every value that holds the call, as it reads a
    /// definition opened once, for as long as what its computation read
    /// holds (`Stepped::computed`). Kept nowhere, a value over the
    /// call, a product by a closed number or the bits of a float, waits on
    /// it again wherever it is held, and the steps that open it are taken
    /// once for each, a unit at a time where a definition goes down a
    /// closed number. O(one elimination).
    fn kept_value(&mut self, spine: &Spine, below: usize, value: Value) -> Result<Stepped, Wrong> {
        if below > 0 {
            return Ok(Stepped::computed(spine, below - 1, value));
        }
        let Some(elimination) = self.machine.region()[spine.lowest()].elimination() else {
            return Ok(Stepped::given(below, value));
        };
        let value = self
            .machine
            .eliminate_value(self.writer, value, elimination)?;
        Ok(Stepped::computed(spine, 0, value))
    }

    /// What a call of a declared function at its arguments is, where its
    /// result names its value (`named_by_equation`) or is one side of a
    /// decision or a checked form (`one_side`): a rigid value, as a call
    /// used whole is, or the bottom of a spine. None where it is no
    /// declared function, the arguments are not one for each binder, or
    /// the result names nothing.
    ///
    /// # Errors
    ///
    /// At the bound of the check.
    pub(crate) fn declared_value(
        &mut self,
        call: Value,
        member: crate::value::RigidNode,
    ) -> Result<Option<Value>, Wrong> {
        let Some(arguments) = member.arguments() else {
            return Ok(None);
        };
        let computed = self.called_value(member, &[arguments], call)?;
        // Used whole, a call with a field left to it stays as it is.
        Ok(computed
            .filter(|computed| !self.leaves_to_call(*computed))
            .map(|computed| computed.value))
    }

    /// Whether a computed call holds a field left to the call it was
    /// computed for.
    fn leaves_to_call(&self, computed: Computed) -> bool {
        let Some(tuple) = computed.value.as_it_stands().tuple() else {
            return false;
        };
        let count = self.machine.region()[tuple].fields().count();
        (0..count).any(|field| self.left_to_call(computed, field))
    }

    /// Whether the field of that number of a computed call is that field
    /// of the call it was computed for: one its equation leaves to it.
    fn left_to_call(&self, computed: Computed, field: u32) -> bool {
        let Some(tuple) = computed.value.as_it_stands().tuple() else {
            return false;
        };
        let fields = self.machine.region()[tuple].fields();
        let Some(neutral) = (field < fields.count())
            .then(|| self.machine.region().argument(fields, field))
            .flatten()
            .and_then(|value| value.as_it_stands().neutral())
        else {
            return false;
        };
        let node = self.machine.region()[neutral];
        matches!(node.elimination().and_then(Elimination::projection), Some(at) if at == field)
            && node.eliminated() == Some(computed.call)
    }

    /// A declared member called on runs of arguments, as `declared_value`
    /// says, with the call it was computed for: computed once for each
    /// shape of the member at its arguments, while what it read holds
    /// (the top of the module, One answer for each shape). O(the
    /// arguments) where it was computed before.
    ///
    /// # Errors
    ///
    /// At the bound of the check, and for a value no typed term has.
    fn called_value(
        &mut self,
        member: crate::value::RigidNode,
        runs: &[crate::value::Arguments],
        call: Value,
    ) -> Result<Option<Computed>, Wrong> {
        if !self.is_external(member) {
            return Ok(None);
        }
        let mut arguments = Vec::with_capacity(runs.len());
        for run in runs {
            for position in 0..run.count() {
                arguments.push(
                    self.machine
                        .region()
                        .argument(*run, position)
                        .ok_or(Wrong::malformed())?,
                );
            }
        }
        let shape = self.call_shape_number(member.mention(), &arguments)?;
        let kept = self.work.limits().tuning.shortcuts.called;
        if kept && let Some(kept) = self.kept_answer::<crate::memos::Called>(shape) {
            return Ok(Some(self.machine.values().answer(kept)));
        }
        if kept && let Some(kept) = self.kept_answer::<crate::memos::Uncomputed>(shape) {
            self.machine.values().answer(kept);
            return Ok(None);
        }
        // A call met inside its own computation is not opened.
        if !self.kept.comparisons_mut().call_begins(shape) {
            return Ok(None);
        }
        let start = self.reading_starts();
        let met_again = self.kept.comparisons().calls_met_again();
        let value = self.computed_call(member, runs, Some(call));
        self.kept.comparisons_mut().call_ends();
        let Some(value) = value? else {
            // That it computes nothing waits on what it read, and is not
            // kept where a call inside it was left as it stood.
            if self.kept.comparisons().calls_met_again() == met_again {
                let reads = self.reads_since(start);
                self.kept
                    .memos_mut()
                    .keep_answer::<crate::memos::Uncomputed>(shape, (), reads);
            }
            return Ok(None);
        };
        let computed = Computed { value, call };
        let reads = self.reads_since(start);
        self.kept
            .memos_mut()
            .keep_answer::<crate::memos::Called>(shape, computed, reads);
        Ok(Some(computed))
    }

    /// Whether a member is declared with no body, `external`.
    fn is_external(&self, member: crate::value::RigidNode) -> bool {
        self.machine
            .declaration(self.writer, member.global())
            .and_then(Declaration::external)
            .is_some()
    }

    /// A declared member called on runs of arguments, computed as
    /// `declared_value` says.
    fn computed_call(
        &mut self,
        member: crate::value::RigidNode,
        runs: &[crate::value::Arguments],
        call: Option<Value>,
    ) -> Result<Option<Value>, Wrong> {
        match self.known_name(member.global()) {
            Some(Known::Layout) => {
                let layout = self.kept.externals().layout;
                return layout(self, member, runs);
            }
            Some(Known::Rep { .. }) => {
                let rep = self.kept.externals().rep;
                return rep(self, member, runs);
            }
            // In a run of the checker an allocation never fails.
            Some(Known::Allocates)
                if self.rule_in_force(crate::value::RuleInForce::AllocationNeverFails) =>
            {
                return self.allocated_call(member, runs);
            }
            // Its result is the float literal itself.
            Some(Known::FromBits { .. }) => return Ok(None),
            Some(Known::Lane) => return self.lane_value(member, runs),
            // `unpack(pack(x))` and `pack(unpack(x))` are `x`: the bits
            // are the same.
            Some(Known::Packing { packs, .. }) => {
                let [run] = runs else {
                    return Ok(None);
                };
                if run.count() != 2 {
                    return Ok(None);
                }
                let item = self
                    .machine
                    .region()
                    .argument(*run, 1)
                    .ok_or(Wrong::malformed())?;
                let Some(inner) = self
                    .weak_head(item)?
                    .as_it_stands()
                    .member_applied(self.machine.region())
                else {
                    return Ok(None);
                };
                let Some(given) = inner.arguments().filter(|given| given.count() == 2) else {
                    return Ok(None);
                };
                return Ok(match self.known_name(inner.global()) {
                    Some(Known::Packing { packs: other, .. }) if other != packs => Some(
                        self.machine
                            .region()
                            .argument(given, 1)
                            .ok_or(Wrong::malformed())?,
                    ),
                    _ => None,
                });
            }
            // `outer` of the address of a field is the record's address.
            Some(Known::Outer) => {
                let [run] = runs else {
                    return Ok(None);
                };
                if run.count() != 4 {
                    return Ok(None);
                }
                let field = self
                    .machine
                    .region()
                    .argument(*run, 2)
                    .ok_or(Wrong::malformed())?;
                let field = self.weak_head(field)?;
                return Ok(self.address_of_field(field)?.map(|(record, _)| record));
            }
            _ => {}
        }
        // A result that names no value at any arguments, as the block
        // states it, is not read (the top of the module).
        if self.machine.names_no_value(self.writer, member.global()) {
            return Ok(None);
        }
        let type_ = self.machine.declared_type(self.writer, member.mention())?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        let given: u32 = runs.iter().map(|run| run.count()).sum();
        if given != telescope.count() {
            return Ok(None);
        }
        for run in runs {
            for position in 0..run.count() {
                let argument = self
                    .machine
                    .region()
                    .argument(*run, position)
                    .ok_or(Wrong::malformed())?;
                self.give(&mut telescope, argument)?;
            }
        }
        let result = self.result(&telescope)?;
        match self.named_by_equation(result, call)? {
            Some(computed) => Ok(Some(computed)),
            None => self.one_side(result),
        }
    }

    /// `lane(v, i)` where `v` is a field of a call of a declared function:
    /// what the statements of that call's result say of the lane, as the
    /// top of the module says. Each field after the vector whose type is
    /// an equation of `lane` at the same arguments, under binders that
    /// are the index and propositions, is read with the index given to
    /// its one binder that is no proposition and each proposition proved
    /// on closed values (`proved_closed`); the other side is the lane.
    /// Where two fields hold, the lane is what they give only where the
    /// two convert, so no order of the fields shows. None where no field
    /// holds. O(the fields and their binders), beside the weak head of
    /// `v` and the proofs.
    fn lane_value(
        &mut self,
        lane: crate::value::RigidNode,
        runs: &[crate::value::Arguments],
    ) -> Result<Option<Value>, Wrong> {
        let mut asked = Vec::new();
        for run in runs {
            for position in 0..run.count() {
                asked.push(
                    self.machine
                        .region()
                        .argument(*run, position)
                        .ok_or(Wrong::malformed())?,
                );
            }
        }
        let [.., vector, index] = asked[..] else {
            return Ok(None);
        };
        let vector = self.weak_head(vector)?;
        let Some((call, field)) = self.machine.field_of_call(vector) else {
            return Ok(None);
        };
        let callee = self.machine.region()[call.member()];
        if !self
            .machine
            .declaration(self.writer, callee.global())
            .and_then(Declaration::external)
            .is_some()
        {
            return Ok(None);
        }
        let type_ = self.machine.declared_type(self.writer, callee.mention())?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if call.arguments().count() != telescope.count() {
            return Ok(None);
        }
        for position in 0..call.arguments().count() {
            let argument = self
                .machine
                .region()
                .argument(call.arguments(), position)
                .ok_or(Wrong::malformed())?;
            self.give(&mut telescope, argument)?;
        }
        let result = self.result(&telescope)?;
        let Some(closure) = self.weak_head(result)?.as_it_stands().tuple_type() else {
            return Ok(None);
        };
        let mut fields = self.telescope_of(closure)?;
        let mut found: Option<Value> = None;
        let mut position = 0;
        while fields.given() < fields.count() {
            if position > field {
                let statement = self.parameter(&fields)?;
                if let Some(lane_is) = self.lane_stated(lane, &asked, index, statement)? {
                    match found {
                        None => found = Some(lane_is),
                        Some(before) => {
                            if !self.converts_as_it_stands(before, lane_is)? {
                                return Ok(None);
                            }
                        }
                    }
                }
            }
            let value = self.machine.eliminate_value(
                self.writer,
                call.value(),
                Elimination::Project(position),
            )?;
            self.give(&mut fields, value)?;
            position += 1;
        }
        Ok(found)
    }

    /// What a statement of a result says lane `index` is, where it is an
    /// equation of `lane` at the arguments `asked`: under binders, the
    /// index given to the one that is no proposition and each other
    /// proved on closed values; none where it says nothing of that lane.
    fn lane_stated(
        &mut self,
        lane: crate::value::RigidNode,
        asked: &[Value],
        index: Value,
        statement: Value,
    ) -> Result<Option<Value>, Wrong> {
        let equation = match self.weak_head(statement)?.as_it_stands().function_type() {
            Some(closure) => {
                let mut binders = self.telescope_of(closure)?;
                let mut index_given = false;
                while binders.given() < binders.count() {
                    let type_ = self.parameter(&binders)?;
                    if self.is_proposition(type_)? {
                        if !self.proved_closed(type_)? {
                            return Ok(None);
                        }
                        let proof = self.machine.values().local(type_);
                        self.give(&mut binders, proof)?;
                    } else if index_given {
                        return Ok(None);
                    } else {
                        index_given = true;
                        self.give(&mut binders, index)?;
                    }
                }
                self.result(&binders)?
            }
            None => statement,
        };
        let read = self.weak_head(equation)?.as_it_stands();
        let Some(equal) = self.equality_read(read) else {
            return Ok(None);
        };
        for (side, other) in [(equal.left, equal.right), (equal.right, equal.left)] {
            if self.is_lane_at(lane, asked, side)? {
                return Ok(Some(other));
            }
        }
        Ok(None)
    }

    /// Whether a value is a call of `lane` at the arguments `asked`, read
    /// as evaluation opens it: a rule that compares would read the lane
    /// again. O(the arguments, each compared).
    fn is_lane_at(
        &mut self,
        lane: crate::value::RigidNode,
        asked: &[Value],
        side: Value,
    ) -> Result<bool, Wrong> {
        let side = self.machine.force(self.writer, side)?;
        let (rigid, arguments) = match side.as_it_stands() {
            ValueForm::Rigid(rigid) => match self.machine.region()[rigid].arguments() {
                Some(arguments) => (rigid, arguments),
                None => return Ok(false),
            },
            ValueForm::Neutral(neutral) => {
                let node = self.machine.region()[neutral];
                match (node.of(), node.head(), node.elimination()) {
                    (None, Head::Member(rigid), Some(Elimination::Apply(arguments)))
                        if self.machine.region()[rigid].arguments().is_none() =>
                    {
                        (rigid, arguments)
                    }
                    _ => return Ok(false),
                }
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::FunctionType(_)
            | ValueForm::Function(_)
            | ValueForm::TupleType(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => return Ok(false),
        };
        let called = self.machine.region()[rigid].global();
        if !self.machine.same_global(called, lane.global())
            || arguments.count() as usize != asked.len()
        {
            return Ok(false);
        }
        for (position, &wanted) in asked.iter().enumerate() {
            let argument = self
                .machine
                .region()
                .argument(arguments, position as u32)
                .ok_or(Wrong::malformed())?;
            if !self.converts_as_it_stands(argument, wanted)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The value of a result type `(r: FixedInteger(s, w), same: P(r))`
    /// whose equation names `r`, as the top of the module says.
    fn named_by_equation(
        &mut self,
        result: Value,
        call: Option<Value>,
    ) -> Result<Option<Value>, Wrong> {
        let Some(closure) = self.weak_head(result)?.as_it_stands().tuple_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() != 2 {
            return self.named_by_constructor(closure, call);
        }
        let word_type = self.parameter(&telescope)?;
        let (signed, bits) = match self.numeric(word_type) {
            Ok(Numeric::Fixed {
                signed: Some(signed),
                bits: Some(bits),
            }) => (signed, bits),
            Ok(Numeric::Float { double: Some(_) }) => {
                return self.float_by_equation(closure, word_type);
            }
            // A sign or a width not known yet: a comparison that asked
            // waits on it.
            Err(luminus_rules_block_in_work::run::Refusal::Stuck(_)) => {
                return Ok(None);
            }
            Err(
                luminus_rules_block_in_work::run::Refusal::Wrong(wrong)
                | luminus_rules_block_in_work::run::Refusal::Differs(wrong, _),
            ) => return Err(wrong),
            Ok(Numeric::Other) => return self.named_by_constructor(closure, call),
            // A number of a type whose sign, width or precision is open
            // is named by no constructor: the call stays as it is, and a
            // comparison that asked waits on an unknown the type holds,
            // which reading it notes (`Readings::met`).
            Ok(_) => {
                self.unknown_left(word_type)?;
                return Ok(None);
            }
        };
        let variable = Value::from(self.bind(&mut telescope)?);
        let equation = self.parameter(&telescope)?;
        let read = self.weak_head(equation)?.as_it_stands();
        let Some(equal) = self.equality_read(read) else {
            return Ok(None);
        };
        let (left, right) = (equal.left, equal.right);
        let (read, number) = match self.number_side(left, variable, bits)? {
            Some(read) => (read, right),
            None => match self.number_side(right, variable, bits)? {
                Some(read) => (read, left),
                None => return Ok(None),
            },
        };
        let Some((mut negative, mut magnitude)) = self.closed_integer(number)? else {
            // A number that waits on an unknown may be closed once it is
            // solved: the read noted it (`Readings::met`), and a comparison
            // that asked waits on it.
            return Ok(None);
        };
        // The number modulo the size of the range: within the range one
        // value has it, the number itself below half the size and that
        // less the size above.
        if read == Side::Modulo {
            use luminus_structures::natural;
            let size = natural::shifted_left(&[1], u64::from(bits));
            let half = natural::shifted_left(&[1], u64::from(bits - 1));
            if negative || !natural::compare(&magnitude, &size).is_lt() {
                return Ok(None);
            }
            if !natural::compare(&magnitude, &half).is_lt() {
                magnitude = natural::difference(&size, &magnitude).ok_or(Wrong::malformed())?;
                negative = true;
            }
        }
        if !fits(signed, bits, negative, &magnitude) {
            return Ok(None);
        }
        let magnitude = self.machine.magnitude(&magnitude)?;
        let word = self.machine.values().literal(LiteralNode::Word {
            of: word_type,
            negative,
            magnitude,
        });
        // The proof is a new variable of the equation at the value.
        let mut at_value = self.telescope_of(closure)?;
        self.give(&mut at_value, word)?;
        let proof_type = self.parameter(&at_value)?;
        let proof = Value::from(self.machine.values().local(proof_type));
        let fields = self.machine.run_of(&[word, proof]);
        Ok(Some(self.machine.values().tuple(fields)))
    }

    /// A call of an allocator in a run of the checker
    /// (`language/values.md`, The checker's memory): it never fails, and
    /// gives its last field the second constructor at a new address and
    /// new tokens, of origin `Allocated`, and its other fields new tokens.
    /// No store is kept: what a cell holds is the content of its access,
    /// which each read and write takes as an argument, so a read names
    /// its value from it (`named_by_constructor`). Two allocations are
    /// two variables, never one value, whatever order they run in.
    fn allocated_call(
        &mut self,
        member: crate::value::RigidNode,
        runs: &[crate::value::Arguments],
    ) -> Result<Option<Value>, Wrong> {
        let type_ = self.machine.declared_type(self.writer, member.mention())?;
        let Some(closure) = self.weak_head(type_)?.as_it_stands().function_type() else {
            return Ok(None);
        };
        let mut telescope = self.telescope_of(closure)?;
        let given: u32 = runs.iter().map(|run| run.count()).sum();
        if given != telescope.count() {
            return Ok(None);
        }
        for run in runs {
            for position in 0..run.count() {
                let argument = self
                    .machine
                    .region()
                    .argument(*run, position)
                    .ok_or(Wrong::malformed())?;
                self.give(&mut telescope, argument)?;
            }
        }
        let result = self.result(&telescope)?;
        let Some(closure) = self.weak_head(result)?.as_it_stands().tuple_type() else {
            return Ok(None);
        };
        let mut fields = self.telescope_of(closure)?;
        let mut values = Vec::with_capacity(fields.count() as usize);
        while fields.given() + 1 < fields.count() {
            let type_ = self.parameter(&fields)?;
            let token = Value::from(self.machine.values().allocated(type_));
            self.give(&mut fields, token)?;
            values.push(token);
        }
        let made = self.parameter(&fields)?;
        let Some(of) = self
            .weak_head(made)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let parameters = of.given();
        if parameters.count() != 1 {
            return Ok(None);
        }
        let held = self
            .machine
            .region()
            .argument(parameters, 0)
            .ok_or(Wrong::malformed())?;
        let inside = match self.weak_head(held)?.as_it_stands().tuple_type() {
            Some(closure) => {
                let mut parts = self.telescope_of(closure)?;
                let mut inside = Vec::with_capacity(parts.count() as usize);
                while parts.given() < parts.count() {
                    let type_ = self.parameter(&parts)?;
                    let part = Value::from(self.machine.values().allocated(type_));
                    self.give(&mut parts, part)?;
                    inside.push(part);
                }
                let inside = self.machine.run_of(&inside);
                self.machine.values().tuple(inside)
            }
            None => self.machine.values().allocated(held).into(),
        };
        let arguments = self.machine.run_of(&[held, inside]);
        let some =
            self.machine
                .constructed(self.writer, of, OptionForm::Some.number(), arguments)?;
        values.push(some);
        let values = self.machine.run_of(&values);
        Ok(Some(self.machine.values().tuple(values)))
    }

    /// The value of a result type `(r: T, ..., same: P(r), ...)` whose
    /// equation names `r`: `P(r)` comes to `Equal(r, v)` or `Equal(v, r)`,
    /// with `v` not naming `r`, or to `Equal(C(.., r, ..), C(.., v, ..))`,
    /// one constructor on both sides, so `r` is `v` by its injectivity, as
    /// `read` names the value it gives by its content
    /// (`language/memory.md`, `Access`: reading is knowing). The equation
    /// is the first field after `r` that names it; each field between,
    /// whose type does not name `r`, is that field of the call, which
    /// nothing opens (`left_to_call`), and `v` may name it: so
    /// `freeze_bytes` names its numbers over the numbers its undefined
    /// bytes became, one value however often it is read, which the
    /// checker does not know (`language/values.md`, The checker's
    /// memory). A call read where no call is at hand, a side of a
    /// decision, has no such field. Each field after the
    /// equation is a new variable too, a proof or a token, which nothing
    /// reads. None for any other result. O(the fields, and the weak heads
    /// of the sides of each equation).
    fn named_by_constructor(
        &mut self,
        closure: crate::value::Closure,
        call: Option<Value>,
    ) -> Result<Option<Value>, Wrong> {
        let mut telescope = self.telescope_of(closure)?;
        if telescope.count() < 2 {
            return Ok(None);
        }
        let named = self.bind(&mut telescope)?;
        let variable = Value::from(named);
        let mut between = Vec::new();
        let value = loop {
            if telescope.given() >= telescope.count() {
                return Ok(None);
            }
            let type_ = self.parameter(&telescope)?;
            if let Some(value) = self.named_value(type_, variable, (named, call))? {
                break value;
            }
            let Some(call) = call else {
                return Ok(None);
            };
            if self.names_any(type_, &[named])? {
                return Ok(None);
            }
            let position = telescope.given();
            let field = self
                .machine
                .eliminated(call, Elimination::Project(position))?;
            self.give(&mut telescope, field)?;
            between.push(field);
        };
        let mut at_value = self.telescope_of(closure)?;
        self.give(&mut at_value, value)?;
        let mut fields = vec![value];
        for field in between {
            self.give(&mut at_value, field)?;
            fields.push(field);
        }
        while at_value.given() < at_value.count() {
            let type_ = self.parameter(&at_value)?;
            let field = Value::from(self.machine.values().local(type_));
            self.give(&mut at_value, field)?;
            fields.push(field);
        }
        let fields = self.machine.run_of(&fields);
        Ok(Some(self.machine.values().tuple(fields)))
    }

    /// What an equation names the variable `variable` as: the other side
    /// where one side is the variable and the other does not name it, or
    /// the field at its place where both sides are one constructor. None
    /// for any other type. A side that is a field of `call` itself, one
    /// the result leaves to the call, is no constructor and is not opened:
    /// its weak head is the call computed, which is what is being read.
    fn named_value(
        &mut self,
        equation: Value,
        variable: Value,
        (named, call): (crate::value::Local, Option<Value>),
    ) -> Result<Option<Value>, Wrong> {
        let read = self.weak_head(equation)?.as_it_stands();
        let Some(equal) = self.equality_read(read) else {
            return Ok(None);
        };
        for (one, other) in [(equal.left, equal.right), (equal.right, equal.left)] {
            if self.machine.force(self.writer, one)? == variable
                && !self.names_any(other, &[named])?
            {
                return Ok(Some(other));
            }
        }
        let side = |check: &mut Self, value| -> Result<Option<Written>, Wrong> {
            if let (Some(call), Some(field)) = (
                call,
                check
                    .machine
                    .force(check.writer, value)?
                    .as_it_stands()
                    .neutral(),
            ) && check.machine.region()[field].eliminated() == Some(call)
            {
                return Ok(None);
            }
            let head = check.weak_head(value)?;
            let Some(rigid) = check.machine.constructor_of(check.writer, head)? else {
                return Ok(None);
            };
            // The parameters too: two values of one constructor at one
            // type, compared argument by argument as the call is written.
            let given = rigid.arguments();
            let mut fields = Vec::with_capacity(given.count() as usize);
            for position in 0..given.count() {
                fields.push(
                    check
                        .machine
                        .region()
                        .argument(given, position)
                        .ok_or(Wrong::malformed())?,
                );
            }
            Ok(Some((rigid, fields)))
        };
        let (Some((left, written)), Some((right, values))) =
            (side(self, equal.left)?, side(self, equal.right)?)
        else {
            return Ok(None);
        };
        if !self.machine.same_global(left.global(), right.global()) || written.len() != values.len()
        {
            return Ok(None);
        }
        let mut named_as = None;
        for (field, value) in written.iter().zip(&values) {
            if self.machine.force(self.writer, *field)? == variable {
                named_as = Some(*value);
            }
        }
        Ok(named_as)
    }

    /// The value of a result type `(r: Float(p), same: P(r))` whose
    /// equation names the bits of `r`: the float literal of those bits
    /// (`floats.rs`).
    fn float_by_equation(
        &mut self,
        closure: crate::value::Closure,
        float_type: Value,
    ) -> Result<Option<Value>, Wrong> {
        let mut telescope = self.telescope_of(closure)?;
        let variable = Value::from(self.bind(&mut telescope)?);
        let equation = self.parameter(&telescope)?;
        let read = self.weak_head(equation)?.as_it_stands();
        let Some(equal) = self.equality_read(read) else {
            return Ok(None);
        };
        let (from_bits, number) = match self.reads_bits_of(equal.left, variable)? {
            Some(from_bits) => (from_bits, equal.right),
            None => match self.reads_bits_of(equal.right, variable)? {
                Some(from_bits) => (from_bits, equal.left),
                None => return Ok(None),
            },
        };
        let Some((false, magnitude)) = self.closed_integer(number)? else {
            return Ok(None);
        };
        let Some(float) = self
            .weak_head(float_type)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let given = float.given();
        let precision = self
            .machine
            .region()
            .argument(given, 0)
            .ok_or(Wrong::malformed())?;
        let Some(literal) = self.float_of_bits(from_bits, precision, &magnitude)? else {
            return Ok(None);
        };
        let mut at_value = self.telescope_of(closure)?;
        self.give(&mut at_value, literal)?;
        let proof_type = self.parameter(&at_value)?;
        let proof = Value::from(self.machine.values().local(proof_type));
        let fields = self.machine.run_of(&[literal, proof]);
        Ok(Some(self.machine.values().tuple(fields)))
    }

    /// The value of a result type of two constructors of one field each,
    /// `Decision(P)` or a checked form's `Result(T, E)`: the first whose
    /// field computes, a record whose equation names its value
    /// (`named_by_equation`), or a proposition proved on closed numbers
    /// alone (`proved_closed`), with its field that value or a new
    /// variable of the proposition, a proof nothing reads. `Not(P)` is
    /// proved where `P` is refuted, so a decision on literals is one side
    /// or the other. O(the fields, each a reading with no hypothesis).
    fn one_side(&mut self, result: Value) -> Result<Option<Value>, Wrong> {
        let Some(former) = self
            .weak_head(result)?
            .as_it_stands()
            .member_applied(self.machine.region())
        else {
            return Ok(None);
        };
        let Some((parameters, sides)) = self.sides(former)? else {
            return Ok(None);
        };
        for (number, telescope) in sides {
            let field = self.parameter(&telescope)?;
            let value = match self.named_by_equation(field, None)? {
                Some(value) => value,
                None => {
                    if !self.proved_closed(field)? {
                        continue;
                    }
                    self.machine.values().local(field).into()
                }
            };
            let given = former.given();
            let mut arguments = Vec::with_capacity(parameters as usize + 1);
            for position in 0..parameters {
                arguments.push(
                    self.machine
                        .region()
                        .argument(given, position)
                        .ok_or(Wrong::malformed())?,
                );
            }
            arguments.push(value);
            let arguments = self.machine.run_of(&arguments);
            return Ok(Some(self.machine.constructed(
                self.writer,
                former,
                number,
                arguments,
            )?));
        }
        Ok(None)
    }

    /// The two constructors of one field each of a type `one_side` reads,
    /// each with its fields at the type's parameters, and how many
    /// parameters the type has; none for any other type. O(the
    /// constructors).
    fn sides(&mut self, former: crate::value::RigidNode) -> Result<Option<Sides>, Wrong> {
        let constructors = self
            .machine
            .constructor_mentions(self.writer, former.mention());
        if constructors.len() != 2 {
            return Ok(None);
        }
        let parameters = self.machine.parameters(self.writer, former.global())?;
        let mut sides = Vec::with_capacity(2);
        for (number, constructor) in ConstructorNumber::each(constructors.len()).zip(constructors) {
            let (Some(telescope), _) = self.fields_of(former, constructor)? else {
                return Ok(None);
            };
            if telescope.count() != parameters + 1 {
                return Ok(None);
            }
            sides.push((number, telescope));
        }
        Ok(Some((parameters, sides)))
    }

    /// Whether a result may name a value at some arguments: its head is a
    /// record (`named_by_equation`), a type of two sides (`one_side`), a
    /// call of a member that is no former, which may compute to either,
    /// or a head that waits (the top of the module). O(the weak head,
    /// and the constructors of a former).
    fn may_name(&mut self, result: Value) -> Result<bool, Wrong> {
        let head = self.weak_head(result)?;
        if !matches!(head.blocking(), crate::value::Blocking::Whole) {
            return Ok(true);
        }
        let read = head.as_it_stands();
        if read.tuple_type().is_some() {
            return Ok(true);
        }
        let Some(applied) = read.member_applied(self.machine.region()) else {
            return Ok(false);
        };
        let former = self
            .machine
            .declaration(self.writer, applied.global())
            .and_then(Declaration::former)
            .is_some();
        Ok(!former || self.sides(applied)?.is_some())
    }

    /// Whether a proposition holds on closed values alone: it computes
    /// to `Unit`; it is an `Equal` whose row is `Unit`, or the negation
    /// of one `refuted_closed` refutes, as two constructors written out;
    /// it is a tuple of such, each under the fields before it; or the
    /// reading of it with no hypothesis has no unknown and what it says,
    /// negated, cannot hold. A proposition that reads a number not closed
    /// is not proved here. O(the fields, each a row or a reading).
    fn proved_closed(&mut self, proposition: Value) -> Result<bool, Wrong> {
        self.nested(|check| check.proved_closed_here(proposition))
    }

    fn proved_closed_here(&mut self, proposition: Value) -> Result<bool, Wrong> {
        let known = |check: &mut Self, row: Option<crate::types::equality::Row>, wanted| {
            Ok::<_, Wrong>(match row {
                Some(crate::types::equality::Row::Type(type_)) => match check
                    .weak_head(type_)?
                    .as_it_stands()
                    .member_applied(check.machine.region())
                {
                    Some(node) => check.known_name(node.global()) == Some(wanted),
                    None => false,
                },
                _ => false,
            })
        };
        match self.weak_head(proposition)?.as_it_stands() {
            ValueForm::Rigid(rigid) => {
                let node = self.machine.region()[rigid];
                if matches!(self.known_name(node.global()), Some(Known::Unit)) {
                    return Ok(true);
                }
                let read = self.weak_head(proposition)?.as_it_stands();
                if let Some(equal) = self.equality_read(read) {
                    let row = self.row(equal)?;
                    if known(self, row, Known::Unit)? {
                        return Ok(true);
                    }
                }
            }
            ValueForm::TupleType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                let unproved = self.over_binders(&mut telescope, |check, _, field| {
                    Ok::<_, Wrong>(match check.proved_closed(field)? {
                        true => Gives::Variable,
                        false => Gives::Stops(()),
                    })
                })?;
                return Ok(unproved.is_none());
            }
            // `Not(P)`: a function of one binder to `Empty`.
            ValueForm::FunctionType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                if telescope.count() == 1 {
                    let negated = self.parameter(&telescope)?;
                    self.bind(&mut telescope)?;
                    let result = self.result(&telescope)?;
                    let empty = match self
                        .weak_head(result)?
                        .as_it_stands()
                        .member_applied(self.machine.region())
                    {
                        Some(node) => self.known_name(node.global()) == Some(Known::Empty),
                        None => false,
                    };
                    if empty && self.refuted_closed(negated)? {
                        return Ok(true);
                    }
                }
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::Function(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => {}
        }
        let Some(reading) = self.read_hole(&[], proposition)? else {
            return Ok(false);
        };
        Ok(reading.problem.unknowns == 0 && !reading.problem.holds(&[]))
    }

    /// Whether a proposition fails on closed values alone: it is
    /// `Empty`, an `Equal` whose row is `Empty`, the negation of one
    /// `proved_closed` proves, a tuple with such a field, or the reading
    /// of it with no hypothesis has no unknown and what it says, negated,
    /// holds. O(the fields, each a row or a reading).
    fn refuted_closed(&mut self, proposition: Value) -> Result<bool, Wrong> {
        self.nested(|check| check.refuted_closed_here(proposition))
    }

    fn refuted_closed_here(&mut self, proposition: Value) -> Result<bool, Wrong> {
        match self.weak_head(proposition)?.as_it_stands() {
            ValueForm::Rigid(rigid) => {
                let node = self.machine.region()[rigid];
                if matches!(self.known_name(node.global()), Some(Known::Empty)) {
                    return Ok(true);
                }
                let read = self.weak_head(proposition)?.as_it_stands();
                if let Some(equal) = self.equality_read(read)
                    && let Some(crate::types::equality::Row::Type(type_)) = self.row(equal)?
                    && let Some(row) = self
                        .weak_head(type_)?
                        .as_it_stands()
                        .member_applied(self.machine.region())
                    && self.known_name(row.global()) == Some(Known::Empty)
                {
                    return Ok(true);
                }
            }
            ValueForm::TupleType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                let stopped = self.over_binders(&mut telescope, |check, _, field| {
                    Ok::<_, Wrong>(match check.refuted_closed(field)? {
                        true => Gives::Stops(()),
                        false => Gives::Variable,
                    })
                })?;
                if stopped.is_some() {
                    return Ok(true);
                }
                return Ok(false);
            }
            ValueForm::FunctionType(closure) => {
                let mut telescope = self.telescope_of(closure)?;
                if telescope.count() == 1 {
                    let negated = self.parameter(&telescope)?;
                    self.bind(&mut telescope)?;
                    let result = self.result(&telescope)?;
                    if let Some(node) = self
                        .weak_head(result)?
                        .as_it_stands()
                        .member_applied(self.machine.region())
                        && self.known_name(node.global()) == Some(Known::Empty)
                    {
                        return self.proved_closed(negated);
                    }
                }
            }
            ValueForm::Sort(..)
            | ValueForm::Constructed(_)
            | ValueForm::Function(_)
            | ValueForm::Tuple(_)
            | ValueForm::Local(_)
            | ValueForm::Unknown(_)
            | ValueForm::Neutral(_)
            | ValueForm::Suspended(_)
            | ValueForm::Over(_)
            | ValueForm::Literal(_) => {}
        }
        let Some(reading) = self.read_hole(&[], proposition)? else {
            return Ok(false);
        };
        Ok(reading.problem.unknowns == 0 && reading.problem.holds(&[]))
    }

    /// How one side of an equation reads the number of a variable of a
    /// fixed integer type of `bits` bits: as it is (`natural` or
    /// `integer` of it), or modulo the size of the range of the type, as
    /// `pattern` reads a signed value. Each step the side opens to is
    /// looked at, so `pattern(r)` is read through its definition. None
    /// for a side that reads it neither way. O(the steps opened).
    // tidy(decides opened_value): a side of an equation read as a number
    fn number_side(
        &mut self,
        side: Value,
        variable: Value,
        bits: u32,
    ) -> Result<Option<Side>, Wrong> {
        let mut at = side;
        loop {
            self.machine.step()?;
            if self.reads_number_of(at, variable)? {
                return Ok(Some(Side::Number));
            }
            if self.modulo_of_number(at, variable, bits)? {
                return Ok(Some(Side::Modulo));
            }
            let forced = self.machine.force(self.writer, at)?;
            match self.opened_value(forced)? {
                Some(next) => at = next,
                None => return Ok(None),
            }
        }
    }

    /// Whether a value is `modulo` of the number of a variable by the
    /// size of the range of its type, two to the `bits`: a call of the
    /// member stated to be `Modulo`.
    fn modulo_of_number(
        &mut self,
        value: Value,
        variable: Value,
        bits: u32,
    ) -> Result<bool, Wrong> {
        let Some(neutral) = self
            .machine
            .force(self.writer, value)?
            .as_it_stands()
            .neutral()
        else {
            return Ok(false);
        };
        let node = self.machine.region()[neutral];
        let (Some(mention), Some(of), Some(arguments)) = (
            node.head().definition(),
            node.of(),
            node.elimination().and_then(Elimination::arguments),
        ) else {
            return Ok(false);
        };
        let global = mention.global();
        let below = self.machine.region()[of];
        if below.of().is_some() || below.elimination().is_some() || arguments.count() != 2 {
            return Ok(false);
        }
        if !matches!(
            self.operation_of(global)?,
            Some((Operation::Modulo, Some(Known::Integer { .. })))
        ) {
            return Ok(false);
        }
        let operand = |check: &Self, at: u32| {
            check
                .machine
                .region()
                .argument(arguments, at)
                .ok_or(Wrong::malformed())
        };
        let (read, by) = (operand(self, 0)?, operand(self, 1)?);
        if !self.reads_number_of(read, variable)? {
            return Ok(false);
        }
        let size = luminus_structures::natural::shifted_left(&[1], u64::from(bits));
        Ok(matches!(
            self.closed_integer(by)?,
            Some((false, magnitude)) if luminus_structures::natural::compare(&magnitude, &size).is_eq()
        ))
    }
}

/// Whether an integer is within the range of a fixed sign and width:
/// from zero to below `2^bits` unsigned, and from `-2^(bits-1)` to below
/// `2^(bits-1)` signed. O(the words).
fn fits(signed: bool, bits: u32, negative: bool, magnitude: &[u32]) -> bool {
    use luminus_structures::natural;
    let width = if signed { bits - 1 } else { bits };
    let limit = natural::shifted_left(&[1], u64::from(width));
    match (signed, negative) {
        (false, true) => false,
        (_, false) => natural::compare(magnitude, &limit).is_lt(),
        (true, true) => natural::compare(magnitude, &limit).is_le(),
    }
}

/// A value written with a constructor, and its arguments.
type Written = (crate::value::ConstructedNode, Vec<Value>);

/// How an equation reads the number of the value it names.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Side {
    /// As it is.
    Number,
    /// Modulo the size of the range of its type.
    Modulo,
}
