//! The mutants of a block: each one change that makes the block wrong
//! by construction, so that the kernel must refuse it.
//!
//! Each operator says where it applies and why what it writes cannot
//! stand. The licence of each is read off the block alone, never off the
//! kernel's answer, so an admitted mutant is a defect of the kernel or of
//! the licence, and is read once.
//!
//! A value is counted, in what follows, where it stands in the body of a
//! function that runs, in no type, and, where it is an argument of a
//! call, the callee is a member whose type is a function that runs and
//! whose binder there is not held `ghost`. A type is used once where it
//! is of a declared former or a declared member whose sort is stated
//! `linear` or `tracked`.
//!
//! Time: one walk of the block, and O(1) at each occurrence for each
//! operator but those that look at the binders near a variable, which
//! look at a bounded number. Space: the changes found.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use luminus_terms::{
    Acts, Block, Class, Declaration, Form, Kind, Kinded, Known, Member, Never, Primitive, Read,
    SequenceStatement, Target, Term,
};

use super::copy::{Change, Edit, Entry, Other, Others, Seen, resolve, shape, walk};

/// One mutant: the operator that wrote it, its kind and its change.
#[derive(Clone, Debug)]
pub struct Mutant {
    pub operator: Operator,
    /// None for a change to a whole member, which is made once for each
    /// member it applies to and not at every place.
    pub kind: Option<MutantKind>,
    pub change: Change,
}

/// The kind of a mutant made at a place: its operator, what its edit
/// writes with no position in it, what the rule that must refuse it
/// reads of the part it changes, the form it changes, the form that
/// form is a term of and which of its terms, and whether it stands in a
/// type and where code runs.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct MutantKind {
    operator: Operator,
    edit: String,
    part: Part,
    form: &'static str,
    within: Option<(&'static str, usize)>,
    in_type: bool,
    runs: bool,
}

impl MutantKind {
    fn at(operator: Operator, block: &Block, seen: &Seen<'_>, edit: &Edit) -> Self {
        let mut written = format!("{edit:?}");
        written.retain(|character| !character.is_ascii_digit());
        Self {
            operator,
            edit: written,
            part: Part::of(block, seen.form, edit),
            form: shape(&seen.form),
            within: seen.within,
            in_type: seen.in_type,
            runs: seen.runs,
        }
    }
}

/// What the rule a mutant breaks reads of the part of a form its edit
/// changes, beside what the edit writes: the mark and the key a binder
/// has, which a change of either is checked against, and whether a
/// branch binds fields and hypotheses, which its names are counted
/// against.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
enum Part {
    Form,
    Binder { mark: Option<Class>, key: bool },
    Branch { fields: bool, hypotheses: bool },
}

impl Part {
    fn of(block: &Block, form: Form<'_, Never>, edit: &Edit) -> Self {
        let binder = |binder: usize| {
            let binders = match form {
                Form::Function { binders, .. } | Form::FunctionType { binders, .. } => binders,
                _ => return Self::Form,
            };
            let written = binders.get(binder);
            Self::Binder {
                mark: written.mark,
                key: written.constant,
            }
        };
        let branch = |number: u32| {
            let Form::Match { branches, .. } = form else {
                return Self::Form;
            };
            branches
                .iter()
                .find(|(at, _)| *at == number)
                .map_or(Self::Form, |(_, branch)| {
                    let read = block.branch_form(branch);
                    Self::Branch {
                        fields: read.fields() > 0,
                        hypotheses: !read.hypotheses.is_empty(),
                    }
                })
        };
        match *edit {
            Edit::Mark { binder: at, .. }
            | Edit::Key { binder: at }
            | Edit::Default { binder: at }
            | Edit::BinderType { binder: at } => binder(at),
            Edit::BranchNumber { from: number, .. }
            | Edit::ExtraField { number }
            | Edit::Hypothesis { number }
            | Edit::DropBranch { number } => branch(number),
            Edit::Poison
            | Edit::Other(_)
            | Edit::Own(_)
            | Edit::Kind(_)
            | Edit::ExtraBinder
            | Edit::GivesUnit
            | Edit::Captures
            | Edit::StepBefore { .. }
            | Edit::NoItems
            | Edit::DropRespects
            | Edit::Swap { .. }
            | Edit::Double { .. }
            | Edit::DropArgument(_)
            | Edit::Collapse(_)
            | Edit::Unheld
            | Edit::FreshFuel { .. }
            | Edit::OtherWay
            | Edit::Negative
            | Edit::Lambda
            | Edit::Applied
            | Edit::Tupled
            | Edit::Grown
            | Edit::TakeConstructor { .. }
            | Edit::OpenToTake { .. }
            | Edit::BindType { .. }
            | Edit::TakeType { .. }
            | Edit::JoinOrder { .. }
            | Edit::JoinWaits { .. }
            | Edit::JoinKey { .. }
            | Edit::JoinSuccessor { .. }
            | Edit::Successor { .. }
            | Edit::NumberType
            | Edit::Huge
            | Edit::Inline
            | Edit::Variable(_)
            | Edit::SortClass(_)
            | Edit::OwnSort { .. }
            | Edit::ShorterCertificate
            | Edit::FewerFacts
            | Edit::SurplusHypothesis
            | Edit::SurplusStep
            | Edit::SurplusRespects => Self::Form,
        }
    }
}

/// The operators. Each variant is one way to break a block, and says why
/// the block it writes cannot stand.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Operator {
    /// A decided hole whose certificate lacks its last step. The last
    /// step of a certificate ends its last branch, so the steps end
    /// before every branch has, and the certificate refutes nothing.
    Certificate,
    /// A decided judgment read off a type (`Objective`, `Splits`,
    /// `Capturable`) without the last fact it holds. A searcher keeps a
    /// fact only where it answered a part the rules did not, and the
    /// kernel reads the type with the facts the term holds alone, so the
    /// part it answered holds by nothing.
    Fact,
    /// A definition whose type is a sort, or a function type whose
    /// result is one, given that sort, at its own site, as its value or
    /// as the body of its function. A sort is a value of the sort one
    /// level above it, so its level is asked one step above itself: a
    /// cycle of levels, which no ranks satisfy.
    OwnSort,
    /// An occurrence is `poison`, a value of a type nothing else has.
    /// Every place of a finished term is typed against something, and
    /// `Poison` converts with no type but itself: no place takes it.
    Poison,
    /// A function written with another kind than its type: the rule of a
    /// function asks the kind of its type.
    Kind,
    /// A binder of a function written with a mark its type does not give,
    /// which holds the value otherwise at some instance or which the type
    /// cannot have (`other_holding`): two marks that hold it alike are one
    /// binder.
    Mark,
    /// A binder of a function written a key where its type has none, or
    /// none where its type has one: the rule of a function asks that the
    /// two agree.
    Key,
    /// A function with one binder more than its type has.
    ExtraBinder,
    /// A branch of a `match` given to a constructor the type has not.
    BranchNumber,
    /// A branch binds one name more than its constructor has fields.
    ExtraField,
    /// A branch states `Unit` for a hypothesis, which is no `Equal`.
    Hypothesis,
    /// A `match` with no default, on a variable of a closed type of no
    /// index and of no value, which no branch around it may refine, loses
    /// the branch of a constructor: each constructor of such a type fits.
    DropBranch,
    /// Two arguments of a call, each a constructor of another `type`,
    /// trade places. The first of them was taken by its binder at a type
    /// of its own former under the arguments before it, which are not
    /// changed; a constructor of another former is never of that type.
    Swap,
    /// A call gives one argument fewer: a call gives every argument.
    DropArgument,
    /// A mend takes one piece fewer: a mend takes a piece for each field
    /// the cut of its content gives (`cells.rs`).
    DropPiece,
    /// A call where values are counted, of a member whose result is of
    /// the closed type of one of its binders, is the argument it gives
    /// there alone: another argument, a variable of a type used once
    /// given to a counted binder, loses its use on that path.
    Collapse,
    /// The address of a view is the address it views alone: an address
    /// of the some-type, a tuple type whose last binder is the type of the
    /// view, which no tuple type of it is, where the view's type is asked.
    Unviewed,
    /// A move of a view is made the other way: the token taken is then
    /// read as at the view, whose address is a view of the address of the
    /// access given, and no address is a view of itself.
    OtherWay,
    /// A variable of a type used once, counted, is given a second time
    /// in place of another argument of the same closed type.
    Double,
    /// The value a call of a member stated `Held` (`held`, `held_bounded`)
    /// stands on, its last argument, is `arbitrary` of the type its first
    /// gives: a call of a member with no body, which names no value the
    /// program holds, so what the call states of a value in hand does not
    /// hold of it (`language/memory.md`, Arrays; `NotInHand`).
    Unheld,
    /// A counted variable of a type used once stands where another of the
    /// same closed type was: the first is used once less on its path and
    /// the second once more.
    Exchange,
    /// A call of a member whose type is a tracked function, given
    /// variables at two binders not held `ghost` of types stated used
    /// once, gives the first at both. Where code runs the call counts the
    /// first twice; where nothing runs it is a look, which takes each of
    /// its tokens once, or no term (`language/tokens.md`, A look); and
    /// where the two types differ the first is not of the second binder's
    /// type.
    DoubleLook,
    /// A binder of a definition, of a type stated used once and of no
    /// mark, that its body gives where code runs to a binder not held
    /// `ghost` of a member whose type is a tracked function, is held
    /// `ghost`, in its type and in its body alike. Where the call counts,
    /// it counts an erased value; where nothing runs it is a look, which
    /// takes a token the program holds, or no term.
    UnheldToken,
    /// A variable bound by a lambda that runs is, at one place, a
    /// variable of the program around the lambda, of the same closed
    /// type, whose values exist where code runs, which no branch around
    /// may refine.
    Capture,
    /// A field of a constructor that mentions its own former mentions it
    /// to the left of an arrow, where no argument of a declared former
    /// stated `unused` stands around it: no value holds such an argument,
    /// and positivity reads nothing there.
    Negative,
    /// The mention of its own former a constructor ends in is `Poison`.
    ConstructorResult,
    /// A field of a constructor of a proposition is of type `Poison`,
    /// no proposition and not known to be objective.
    FieldNotObjective,
    /// A field of a constructor, past the parameters of its former, not
    /// held `ghost` and of a `type` that is no proposition, is of type
    /// `OfItsThread`, of which no `NoMask` holds: a value of one thread
    /// stored in a value that may cross to another (LUS4025).
    FieldOfItsThread,
    /// A constructor of no field, where no type is a function type, is
    /// the body of a function.
    Lambda,
    /// A sequence that takes a value apart is called, where nothing says
    /// its type.
    Applied,
    /// A variable is read as the field of a tuple of it alone, where
    /// nothing says the type of the tuple.
    Tupled,
    /// A statement that takes a value apart takes it as the constructor
    /// of another of its branches.
    TakeConstructor,
    /// A statement that opens a record takes it apart as a `type`.
    OpenToTake,
    /// A statement that takes a value apart states the type `Poison` for
    /// its sequence, which no type of a sequence fits.
    TakeType,
    /// A statement that binds a name states the type `Poison` for it,
    /// which no value but `poison` is of.
    BindType,
    /// A number or a list stated at the type `Poison`.
    NumberType,
    /// A number of 97 bits at an integer type of a fixed width.
    Huge,
    /// A variable bound to a call of an action, given to a counted
    /// binder, is that call.
    Inline,
    /// The declared type of a member, stated `Type` of a class, is bare
    /// `Type`.
    BareType,
    /// A declared value not held `ghost` is of `Once`, a type used once,
    /// at the top level. One held `ghost` is erased, and of a type used
    /// once it stands.
    DeclaredOnce,
    /// A binder of the type of a definition, a function type that runs,
    /// with no mark, no key and of a type whose values exist where code
    /// runs, is given the default the checker finds.
    Default,
    /// A call of a definition in its own body, where code runs, that
    /// gives a binder of a sort its own binder of a sort, gives `Grow` of
    /// it: an instance binder that grows around a cycle of the block, so
    /// the copies never end (`language/values.md`, Keys).
    Grown,
    /// A binder of a definition that runs, of no mark and no key, of a
    /// type whose values exist where code runs, that its body never reads
    /// and that no member of its block calls, is of `Poison` in its type
    /// and in its function alike: a declared type of class `free` the
    /// backend's table does not hold, so a binder that runs has no
    /// layout (`language/compilation.md`, Layout).
    Unlaid,
    /// A binder of a definition, of a type whose values exist where code
    /// runs, that its body counts and that is no key and not held `ghost`
    /// already, is held `ghost`, in its type and in its body alike: the
    /// scrutinee of a `match` counts where the `match` gives a value in
    /// the program or a branch of it runs (`scrutinees`).
    Ghost,
    /// A binder of a definition of a type stated used once, with no mark,
    /// is held `free`, in its type and in its body alike: a mark the type
    /// cannot have.
    MarkFree,
    /// A binder of a definition of a type stated `linear`, with no mark,
    /// given where a value is counted to a binder of no mark of a type
    /// stated `linear` or `free`, is held `tracked`: a token where a value
    /// runs.
    MarkTracked,
    /// A binder of a definition of a type stated `free`, with no mark,
    /// given where a value is counted to a binder of no mark of a type
    /// stated `free`, is held `linear`: a value used once copied. Not a
    /// key, written `constant`: its argument is a closed value computed
    /// in each copy, where nothing is counted, so a mark on it changes
    /// nothing (`language/values.md`, Keys).
    MarkLinear,
    /// A binder of a definition that runs, held `ghost`, of a type stated
    /// used once, loses its mark: no counted place uses it, so it is used
    /// on no path.
    Unghost,
    /// A `match` on a class of a quotient loses its proof that related
    /// values give one value: its type is no proposition, since it holds
    /// one.
    DropRespects,
    /// A form of evidence holds one part more: a decided hole a
    /// hypothesis of type `poison` after its last, a certificate a sum of
    /// the fact it ends at before its last step, a `match` with no proof
    /// that related values give one value such a proof, `poison`. A part
    /// a rule reads is checked and `poison` has no type; the hypothesis
    /// states no fact, so no step reads it, the sum is read by no step,
    /// and a `match` that held no proof owed none: a part no rule reads
    /// is refused for that (`Unread`).
    Surplus,
    /// A definition whose result holds values where code runs, called
    /// where code runs and counts in another member, or whose body calls
    /// an action where code runs, is erased, in its type and in its body
    /// alike. A call in its own body runs nothing once it is erased.
    Erased,
    /// A tracked function, a definition one of whose binders or whose
    /// result is an `Opened`, is one that runs, in its type and in its
    /// body alike: a function type that runs holds no `Opened`
    /// (`language/concurrency.md`, Invariants; `OpenedPassed`).
    Untracked,
    /// A definition stated to be an action is stated to be none, or the
    /// other way: the block states the least set of actions, each shown
    /// by a reason, so the first has a reason and the second none.
    Acts,
    /// A definition whose cycle goes down by a list is stated to go down
    /// by none: a list is stated only where its cycle calls itself.
    Order,
    /// A join point that goes down by a list, or is `unbounded`, is
    /// stated to go down by none: it calls itself, as `unbounded` says of
    /// a loop that does, so no call of it goes down by an empty list.
    JoinOrder,
    /// A join point whose turns wait is stated to wait on the binder after
    /// the one they do: a turn that waits spends a wait on its own binder
    /// alone (`luminus_kernel`, `Passed::Waited`), so such a call goes down
    /// at no place.
    JoinWaits,
    /// A call of a member of the cycle from inside a join point, whose
    /// fuel is a piece of the caller's, `fuel.below(m, proof)`, passes
    /// the maker of the fuel at `m` in its place, as the entry of the
    /// member passes it (`luminus_elaborator`, `measure.rs`): the step of
    /// the counterexample of the model (`waits/counterexample.v`). A
    /// fuel made fresh is no piece of the caller's, so the call goes
    /// down at no place, whatever a turn of the loop did to the measure.
    FreshFuel,
    /// A binder of a join point that goes down by a list, or is
    /// `unbounded`, is made a key in its type and in its function alike:
    /// the binder is what each call of the join point gives it, a value
    /// each round of the program passes on, so the checker cannot fix
    /// it, and a constant there is on a path it does not decide.
    JoinKey,
    /// A binder of a join point whose type calls a declared former on a
    /// field of the `Natural` of an earlier binder held `ghost` and of a
    /// tuple type, the parts a loop's head opened (`luminus_elaborator`,
    /// `heads.rs`), calls it on `.Successor` of that field, in its type
    /// and in its function alike. A join point of a loop is called where
    /// its statement stands, with the token at the former called on the
    /// field's value there; a former is called on one value as on
    /// another only where they are one, and no natural is its own
    /// successor.
    JoinSuccessor,
    /// A place a definition holds what may not end at is stated not to
    /// hold it: the places stated are the least that cover what its body
    /// holds, each covering a place the body logs that no other covers.
    Ends,
    /// A member whose type gives a `Natural` is stated to give a proof.
    GivesProof,
    /// A `type` stated `Unit` is stated `Empty`, and the other way; one
    /// of several constructors is stated `Unit`.
    Known,
    /// The block states it reads a rule of computation from one of its
    /// own members, which is no lemma of another block.
    OwnRule,
    /// A statement that runs a call of a function of no binder stands just
    /// before a statement, in code that runs, whose value is a call that
    /// gives an `Opened` of an invariant of a kind written as a
    /// constructor other than `.Local`: while the invariant is open, a
    /// call that runs is no instruction it admits (LUS4024).
    StepWhereOpened,
    /// The cells of a `.Sequential(cells)` invariant opened in a sequence
    /// that calls a sequential instruction, written as a list, are the
    /// list of no cell wherever the block holds them: the one instruction
    /// of the region stands at an address not among them (LUS4029).
    EmptyCells,
    /// A definition no member of its block mentions, whose body holds a
    /// lambda that runs outside a type position, takes one binder more,
    /// held `ghost`, of type `Unshared`, in its type and in its body
    /// alike, and the first such lambda reads it first: a value of a
    /// `ghost` type that no instance says `Capturable`, captured (LUS4028).
    /// A lambda in a type position captures nothing (`language/syntax.md`,
    /// What no lambda captures).
    CaptureOfFact,
    /// A definition that counts a binder of a type used once gives the
    /// value of `Unit`, in its type and in its body alike: a value of a
    /// type that can be built ends no path, so nothing excuses the binder
    /// it leaves unused (`language/syntax.md`, A path that has ended).
    GivesUnit,
    /// The block is shown in a scope that answers no member for one row it
    /// states it read in a role (`Known::stating`). An admitted block
    /// states only the rows its walk asked, so the kernel asks that row
    /// again, and the block states a member where none answers.
    Unanswered,
    /// A former states more parameters than its type has binders.
    Parameters,
    /// A declared member states `strict` the binder past those of its
    /// type: a polarity is stated only of a binder of a sort.
    Polarity,
    /// The first member's declared type is a mention of the last member,
    /// declared after it.
    Undeclared,
    /// The block shown at a bound of no step: a block that types a body
    /// takes one at least.
    Bound,
    /// The block shown to a kernel that admitted none of the blocks it
    /// imports.
    NotAdmitted,
    /// The ranks shown with the block, the first above zero of a sort of
    /// the block one lower. The ranks found are the least, so such a
    /// rank is forced by a fact about levels, which the one lowered
    /// breaks.
    Ranks,
    /// A mutant of each kind refused for a fact about levels, shown with
    /// ranks that answer yes to every fact and give every level the
    /// highest rank. The mutant closes a cycle of levels, or asks what
    /// no level can be: no ranks make it stand, so the check of the
    /// table refuses it, a step above the highest rank included.
    Agreeing,
    /// Every mutant refused for a fact about levels, shown with the least
    /// ranks found along the facts kept and the edges of the blocks read
    /// and through no link of two mentions made one, so that they tie no
    /// level under one to the same path under the other. The mutant
    /// closes a cycle of levels or asks what no level can be, and the
    /// check of the table reads the links from every level the ranks
    /// raised (`level.rs`, `check_table`): it refuses the mutant whatever
    /// the ranks tied.
    Untied,
}

/// Whether a binder of the type of a member is a key.
fn is_key(block: &Block, member: Member, binder: usize) -> bool {
    let Some(declaration) = block.declaration(member) else {
        return false;
    };
    match block.form(declaration.type_()) {
        Form::FunctionType { binders, .. } if binder < binders.len() => {
            binders.get(binder).constant
        }
        _ => false,
    }
}

/// The scrutinees of the `match`es where code runs, of a type whose
/// values exist where code runs, held at no mark that erases, split by
/// what holding one `ghost` does (`language/theory.md`, rule 5).
struct Scrutinees {
    /// Where the `match` gives a value in the program, or a branch runs:
    /// held `ghost`, the `match` has no tag to look at, and is refused.
    refused: BTreeSet<(Member, usize)>,
    /// Where the `match` gives a value out of the program and no branch
    /// runs: it runs nothing, so held `ghost` it is admitted. By the
    /// occurrence of the scrutinee.
    admitted: BTreeMap<usize, (Member, usize)>,
}

/// Splits the scrutinees of a block (`Scrutinees`). A branch runs where,
/// where code runs, it calls an action (`calls_an_action`), mentions a
/// value in the program used once, or gives a name it binds to a binder
/// in the program, which held `ghost` a field of the scrutinee is not: the oracle's reading of what runs,
/// which each side holds to the kernel's, a branch read as running where
/// the kernel reads none by a `Ghost` mutant admitted, the other way by
/// the converse (`ghost_stands`). O(the occurrences times the depth of a
/// running one).
fn scrutinees(block: &Block, others: &Others) -> Scrutinees {
    // Each `match` with such a scrutinee: its occurrence, the
    // scrutinee's, its binder, and whether its value is in the program.
    let mut matches = BTreeMap::new();
    let mut parents = BTreeMap::new();
    let mut running = Vec::new();
    let mut seen = |seen: Seen<'_>| {
        parents.insert(seen.at, seen.parent);
        if !seen.runs {
            return;
        }
        match seen.form {
            Form::Match { motive, .. } => {
                if let Some(Entry {
                    origin: Some(origin),
                    held: Some((type_, mark)),
                    ..
                }) = seen.scrutinee
                    && mark != Some(Class::Ghost)
                    && holds_at_run(block, type_)
                {
                    let value = block.branch_form(motive).body;
                    // Held `ghost`, a binder of a type stated used once no
                    // longer makes its function an action by its type,
                    // which the block states (rule 6): refused too.
                    let refused = !out_of_program(block, value) || stated_once(block, type_);
                    // The scrutinee is the first term the walk reads.
                    matches.insert(seen.at, (seen.at + 1, origin, refused));
                }
            }
            // A call of a function value, as of the join point of a body
            // several rows share, runs what its body runs, which stands
            // outside the branch: read as running.
            Form::Application { function, .. }
                if calls_an_action(block, function)
                    || matches!(block.form(function), Form::Variable(_)) =>
            {
                running.push(seen.at);
            }
            _ => {}
        }
        if let Some(variable) = &seen.variable {
            let in_program = match variable.entry.held {
                // A value in the program used once: one that is copied
                // runs nothing where it is used (rule 5).
                Some((type_, mark)) => {
                    mark != Some(Class::Ghost)
                        && holds_at_run(block, type_)
                        && stated_once(block, type_)
                }
                // A name a branch binds: given to a binder in the program
                // of a function that runs, it is a value in the program.
                None => seen.argument_of.is_some_and(|(callee, position)| {
                    callee_binders(block, callee).is_some_and(|(binders, _)| {
                        binders
                            .get(position)
                            .is_some_and(|&(mark, _)| mark != Some(Class::Ghost))
                    })
                }),
            };
            if in_program {
                running.push(seen.at);
            }
        }
    };
    walk(block, others, &mut seen);
    let mut branch_runs = BTreeSet::new();
    for at in running {
        let mut child = at;
        let mut around = parents.get(&at).copied().flatten();
        while let Some(parent) = around {
            if let Some(&(scrutinee, _, _)) = matches.get(&parent)
                && child != scrutinee
            {
                branch_runs.insert(parent);
            }
            child = parent;
            around = parents.get(&parent).copied().flatten();
        }
    }
    let mut split = Scrutinees {
        refused: BTreeSet::new(),
        admitted: BTreeMap::new(),
    };
    for (at, (scrutinee, origin, refused)) in matches {
        if refused || branch_runs.contains(&at) {
            split.refused.insert(origin);
        } else {
            split.admitted.insert(scrutinee, origin);
        }
    }
    split
}

/// Whether a call where code runs calls an action (`language/theory.md`,
/// rule 6): a member stated an action, or a function that runs whose
/// type takes or gives a value used once, a binder `tracked` or of a type
/// stated used once, or such a result or a field of one. A call of a
/// function that runs and gives a proof, as a fact the checker states of
/// a token, is a term.
fn calls_an_action(block: &Block, function: Term) -> bool {
    let Form::Mention(target, _) = block.form(function) else {
        return false;
    };
    let Some((other, member)) = resolve(block, target) else {
        return false;
    };
    if other.acts(member).is_some_and(Acts::is_action) {
        return true;
    }
    let Some(declaration) = other.declaration(member) else {
        return false;
    };
    let Form::FunctionType {
        kind: Kinded::Is(Kind::Runs),
        binders,
        result,
    } = other.form(declaration.type_())
    else {
        return false;
    };
    let once = |type_: Term| match other.form(type_) {
        Form::TupleType { binders } => {
            (0..binders.len()).any(|index| stated_once(other, binders.get(index).type_))
        }
        _ => stated_once(other, type_),
    };
    (0..binders.len()).any(|index| {
        let binder = binders.get(index);
        binder.mark == Some(Class::Tracked) || once(binder.type_)
    }) || once(result)
}

/// Whether a type's values are out of the program: its head is stated
/// `tracked`, `ghost` or a proposition, or it is a tuple type of such
/// types, as the tokens the paths of a `match` leave are.
fn out_of_program(block: &Block, type_: Term) -> bool {
    if let Form::TupleType { binders } = block.form(type_) {
        return (0..binders.len()).all(|index| out_of_program(block, binders.get(index).type_));
    }
    head(block, type_).is_some_and(|(other, member)| {
        matches!(
            sort_class(other, member),
            Some(Class::Tracked | Class::Ghost | Class::Proposition)
        )
    })
}

/// The converse of `Ghost`: the binders of functions that run that the
/// walk reads only where nothing runs (`copy.rs`, `Seen::runs`: in a
/// type, in an erased function, or inside an argument of a call of an
/// erased callee), of a type whose values exist where code runs, held at
/// no mark that erases and no key. Held `ghost`, each must be admitted, as
/// the copy of the block is. A function mentioned other than as a callee
/// has its type compared, which the mark changes, and is left out; so is
/// a tracked one, which counts what it holds though nothing runs. So the oracle's reading of where nothing
/// runs is held to the kernel's in both ways: a place the oracle read as
/// erased where the kernel counts writes one `Ghost` mutant fewer, which
/// no failure shows, and here the kernel refuses the binder held `ghost`.
/// A binder read inside a call of a member stated `Held` (`held`,
/// `held_bounded`) is left out too: what that call gives holds of a value
/// the program has in hand, which a name held `ghost` is not
/// (`language/memory.md`, Arrays), so its mark is no licence. The
/// scrutinee of a `match` that gives a value out of the program and
/// whose branches run nothing is read where nothing runs
/// (`scrutinees`): such a `match` runs nothing (`language/theory.md`,
/// rule 5). O(the occurrences).
pub fn ghost_stands(block: &Block, others: &Others) -> Vec<(Member, usize)> {
    let admitted = scrutinees(block, others).admitted;
    let mut runs = BTreeSet::new();
    let mut erased = BTreeSet::new();
    let mut callees = BTreeSet::new();
    let mut mentioned = Vec::new();
    // Each occurrence's parent, the calls of a member stated `Held`, and
    // where each variable is read, to find those inside such a call.
    let mut parents = BTreeMap::new();
    let mut held_calls = BTreeSet::new();
    let mut variables = Vec::new();
    let mut seen = |seen: Seen<'_>| {
        parents.insert(seen.at, seen.parent);
        match seen.form {
            Form::Application { function, .. } => {
                callees.insert(function);
                if matches!(block.form(function), Form::Mention(target, _)
                    if resolve(block, target)
                        .is_some_and(|(other, member)| other.known(member) == Some(Known::Held)))
                {
                    held_calls.insert(seen.at);
                }
            }
            Form::Mention(Target::Own(member), _) => mentioned.push((member, seen.term)),
            _ => {}
        }
        let Some(variable) = &seen.variable else {
            return;
        };
        if let Some(origin) = variable.entry.origin {
            variables.push((seen.at, origin));
        }
        let (Some(origin), Some((type_, mark))) = (variable.entry.origin, variable.entry.held)
        else {
            return;
        };
        if mark == Some(Class::Ghost) || !holds_at_run(block, type_) {
            return;
        }
        if seen.runs && !admitted.contains_key(&seen.at) {
            runs.insert(origin);
        } else {
            erased.insert(origin);
        }
    };
    walk(block, others, &mut seen);
    let in_hand: BTreeSet<_> = variables
        .into_iter()
        .filter(|&(at, _)| {
            let mut around = parents.get(&at).copied().flatten();
            while let Some(at) = around {
                if held_calls.contains(&at) {
                    return true;
                }
                around = parents.get(&at).copied().flatten();
            }
            false
        })
        .map(|(_, origin)| origin)
        .collect();
    let valued: BTreeSet<Member> = mentioned
        .into_iter()
        .filter(|(_, term)| !callees.contains(term))
        .map(|(member, _)| member)
        .collect();
    let runs_kind = |member: Member| {
        block.declaration(member).is_some_and(|declaration| {
            matches!(
                block.form(declaration.type_()),
                Form::FunctionType {
                    kind: Kinded::Is(Kind::Runs),
                    ..
                }
            )
        })
    };
    erased
        .difference(&runs)
        .copied()
        .filter(|&(member, binder)| {
            !is_key(block, member, binder)
                && !valued.contains(&member)
                && runs_kind(member)
                && !in_hand.contains(&(member, binder))
        })
        .collect()
}

/// Every mutant of a block, in the order of the operators.
pub fn mutants(block: &Block, others: &Others) -> Vec<Mutant> {
    let mut found = Vec::new();
    let mut members = Members::default();
    {
        let mut seen = |seen: Seen<'_>| occurrence(block, &seen, &mut found, &mut members);
        walk(block, others, &mut seen);
    }
    // A fuel made fresh at the measure where a piece of the caller's
    // stood, with the maker the member's entry passes.
    for (kind, at, callee, measure) in std::mem::take(&mut members.fuels) {
        let Some(&(maker, site)) = members.makers.get(&callee) else {
            continue;
        };
        let edit = Edit::FreshFuel {
            maker,
            site,
            measure,
        };
        found.push(Mutant {
            operator: Operator::FreshFuel,
            kind: Some(kind),
            change: Change::Term { at, edit },
        });
    }
    members.ghost.extend(scrutinees(block, others).refused);
    for member in block.members() {
        stated(block, member, &mut found);
    }
    for row in 0..luminus_kernel::rows_stated(block).len() {
        found.push(Mutant {
            operator: Operator::Unanswered,
            kind: None,
            change: Change::Unanswered(row),
        });
    }
    for (member, binder) in members.ghost {
        // `ghost` on a key changes nothing (`language/values.md`, Keys).
        if is_key(block, member, binder) {
            continue;
        }
        found.push(Mutant {
            operator: Operator::Ghost,
            kind: None,
            change: Change::MarkMember {
                member,
                binder,
                mark: Some(Class::Ghost),
            },
        });
    }
    for (member, binder) in members.unheld {
        found.push(Mutant {
            operator: Operator::UnheldToken,
            kind: None,
            change: Change::MarkMember {
                member,
                binder,
                mark: Some(Class::Ghost),
            },
        });
    }
    for (member, binder, operator, mark) in marks(block, &members.given) {
        found.push(Mutant {
            operator,
            kind: None,
            change: Change::MarkMember {
                member,
                binder,
                mark,
            },
        });
    }
    for (member, binder) in members.unlaid {
        if members.read.contains(&(member, binder)) || members.mentioned.contains(&member) {
            continue;
        }
        found.push(Mutant {
            operator: Operator::Unlaid,
            kind: None,
            change: Change::BinderTypeMember { member, binder },
        });
    }
    for member in members.erased {
        found.push(Mutant {
            operator: Operator::Erased,
            kind: None,
            change: Change::KindMember {
                member,
                kind: Kind::Erased,
            },
        });
    }
    for member in block.members() {
        if members.lambdas.contains(&member)
            && !members.mentioned.contains(&member)
            && matches!(
                block
                    .declaration(member)
                    .map(|declared| block.form(declared.type_())),
                Some(Form::FunctionType { .. })
            )
        {
            found.push(Mutant {
                operator: Operator::CaptureOfFact,
                kind: None,
                change: Change::CapturesMember(member),
            });
        }
        if others.unit_value.is_some() && leaves_once(block, member) {
            found.push(Mutant {
                operator: Operator::GivesUnit,
                kind: None,
                change: Change::GivesUnitMember(member),
            });
        }
        if let Some(Declaration::Definition { type_, .. }) = block.declaration(member)
            && passes_opened(block, type_)
        {
            found.push(Mutant {
                operator: Operator::Untracked,
                kind: None,
                change: Change::KindMember {
                    member,
                    kind: Kind::Runs,
                },
            });
        }
    }
    found
}

/// Whether a type is a tracked function type one of whose binders or
/// whose result is an `Opened` (`Known::Opened`), read as written.
fn passes_opened(block: &Block, type_: Term) -> bool {
    let Form::FunctionType {
        kind: Kinded::Is(Kind::Tracked),
        binders,
        result,
    } = block.form(type_)
    else {
        return false;
    };
    let opened = |type_: Term| {
        let head = match block.form(type_) {
            Form::Application { function, .. } => function,
            _ => type_,
        };
        matches!(block.form(head), Form::Mention(target, _)
            if resolve(block, target)
                .is_some_and(|(other, member)| other.known(member) == Some(Known::Opened)))
    };
    (0..binders.len()).any(|binder| opened(binders.get(binder).type_)) || opened(result)
}

/// The changes to whole members the walk finds licences for.
#[derive(Default)]
struct Members {
    /// Binders of definitions their bodies count.
    ghost: BTreeSet<(Member, usize)>,
    /// Binders of definitions of a type stated used once that their
    /// bodies give where code runs to a binder of a tracked callee.
    unheld: BTreeSet<(Member, usize)>,
    /// Definitions called where code runs and counts, or whose bodies
    /// call an action where code runs.
    erased: BTreeSet<Member>,
    /// Binders of definitions their bodies give to a counted binder of
    /// no mark, with the class that binder's type is stated with.
    given: BTreeSet<(Member, usize, Class)>,
    /// Binders of definitions that run, of no mark and no key, of a type
    /// whose values exist where code runs.
    unlaid: BTreeSet<(Member, usize)>,
    /// Binders of definitions their bodies read.
    read: BTreeSet<(Member, usize)>,
    /// Members of the block a term mentions.
    mentioned: BTreeSet<Member>,
    /// Definitions whose bodies hold a lambda that runs, no join point's.
    lambdas: BTreeSet<Member>,
    /// The lists of the cells of a `.Sequential(cells)` invariant opened
    /// in a sequence that calls a sequential instruction.
    cells: BTreeSet<Term>,
    /// The occurrence of the declared type of the constructor in work,
    /// whose binders are the parameters of its former and its fields.
    constructor_type: Option<usize>,
    /// For each member of the block, the maker a call passes it as its
    /// last argument, a member of another block called on one value:
    /// the mention and whether it has a site.
    makers: BTreeMap<Member, (Target, bool)>,
    /// The calls of a member from inside a join point whose last argument
    /// is a piece of a fuel, `fuel.below(m, proof)`: the kind of the
    /// mutant there, its occurrence, the member and `m`.
    fuels: Vec<(MutantKind, usize, Member, Term)>,
}

/// The first binder of a join point's telescope, after a binder held
/// `ghost` of a tuple type (the opened parts of a loop's head), whose
/// type calls a declared former, an argument of that call whose binder the
/// former declares of the `Natural`, and the former's target
/// (`Operator::JoinSuccessor`).
fn opened_natural(
    block: &Block,
    binders: luminus_terms::Binders<'_>,
) -> Option<(usize, usize, Target)> {
    let opened = (0..binders.len()).find(|&binder| {
        let tuple = binders.get(binder);
        tuple.mark == Some(Class::Ghost)
            && matches!(block.form(tuple.type_), Form::TupleType { .. })
    })?;
    for binder in opened + 1..binders.len() {
        let Form::Application { function, .. } = block.form(binders.get(binder).type_) else {
            continue;
        };
        let Form::Mention(former, _) = block.form(function) else {
            continue;
        };
        let Some((other, member)) = resolve(block, former) else {
            continue;
        };
        let type_ = match other.declaration(member) {
            Some(Declaration::Former { type_, .. } | Declaration::External { type_, .. }) => type_,
            _ => continue,
        };
        let Form::FunctionType {
            binders: declared, ..
        } = other.form(type_)
        else {
            continue;
        };
        for argument in 0..declared.len() {
            let Form::Mention(natural, _) = other.form(declared.get(argument).type_) else {
                continue;
            };
            let Some((at, of)) = resolve(other, natural) else {
                continue;
            };
            if !matches!(at.known(of), Some(Known::Natural)) {
                continue;
            }
            return Some((binder, argument, former));
        }
    }
    None
}

fn term(found: &mut Vec<Mutant>, block: &Block, operator: Operator, seen: &Seen<'_>, edit: Edit) {
    found.push(Mutant {
        operator,
        kind: Some(MutantKind::at(operator, block, seen, &edit)),
        change: Change::Term { at: seen.at, edit },
    });
}

/// What a call says of a fuel (`Operator::FreshFuel`): the maker its
/// last argument is, a member of another block called on one value, kept
/// for the callee, a member of the block; and from inside a join point, a
/// last argument that is a piece of a fuel, `fuel.below(m, proof)`, a
/// field of a variable called on two values, kept with its measure `m`.
fn fuel(block: &Block, seen: &Seen<'_>, function: Term, arguments: &[Term], members: &mut Members) {
    let (Form::Mention(Target::Own(callee), _), Some(&last)) =
        (block.form(function), arguments.last())
    else {
        return;
    };
    let Form::Application {
        function: made_by,
        arguments: given,
    } = block.form(last)
    else {
        return;
    };
    match block.form(made_by) {
        Form::Mention(maker @ Target::Imported(_), site) if given.len() == 1 => {
            members
                .makers
                .entry(callee)
                .or_insert((maker, site.is_some()));
        }
        Form::Projection { value, .. }
            if seen.in_join
                && given.len() == 2
                && matches!(block.form(value), Form::Variable(_)) =>
        {
            let edit = Edit::FreshFuel {
                maker: Target::Own(callee),
                site: false,
                measure: given.get(0),
            };
            let kind = MutantKind::at(Operator::FreshFuel, block, seen, &edit);
            members.fuels.push((kind, seen.at, callee, given.get(0)));
        }
        _ => {}
    }
}

/// The mutants at one occurrence.
fn occurrence(block: &Block, seen: &Seen<'_>, found: &mut Vec<Mutant>, members: &mut Members) {
    term(found, block, Operator::Poison, seen, Edit::Poison);
    if let Form::Mention(Target::Own(mentioned), _) = seen.form {
        members.mentioned.insert(mentioned);
    }
    if let Some(variable) = &seen.variable
        && let Some(origin) = variable.entry.origin
    {
        members.read.insert(origin);
    }
    if seen.root
        && let Some(member) = seen.member
    {
        roots(block, seen, member, found, members);
    }
    if let Some(edit) = own_sort(block, seen) {
        term(found, block, Operator::OwnSort, seen, edit);
    }
    match seen.form {
        Form::Primitive {
            primitive: Primitive::Mend { .. },
            parts,
            ..
        } if parts.len() > 1 => {
            term(
                found,
                block,
                Operator::DropPiece,
                seen,
                Edit::DropArgument(parts.len() - 1),
            );
        }
        Form::Primitive {
            primitive: Primitive::View,
            ..
        } => term(found, block, Operator::Unviewed, seen, Edit::Collapse(0)),
        Form::Primitive {
            primitive: Primitive::Viewed { .. },
            ..
        } => term(found, block, Operator::OtherWay, seen, Edit::OtherWay),
        Form::Function {
            kind: Kinded::Is(kind),
            binders,
            ..
        } => {
            let other = match kind {
                Kind::Runs => Kind::Erased,
                Kind::Erased | Kind::Tracked | Kind::Checked => Kind::Runs,
            };
            term(found, block, Operator::Kind, seen, Edit::Kind(other));
            for binder in 0..binders.len() {
                let written = binders.get(binder);
                if let Some(mark) = other_holding(block, written.mark, written.type_) {
                    let mark = Some(mark);
                    term(
                        found,
                        block,
                        Operator::Mark,
                        seen,
                        Edit::Mark { binder, mark },
                    );
                }
                term(found, block, Operator::Key, seen, Edit::Key { binder });
            }
            term(found, block, Operator::ExtraBinder, seen, Edit::ExtraBinder);
        }
        Form::Match {
            branches, default, ..
        } => {
            for (number, branch) in branches.iter() {
                let to = 1 << 20;
                term(
                    found,
                    block,
                    Operator::BranchNumber,
                    seen,
                    Edit::BranchNumber { from: number, to },
                );
                term(
                    found,
                    block,
                    Operator::ExtraField,
                    seen,
                    Edit::ExtraField { number },
                );
                if !block.branch_form(branch).hypotheses.is_empty() {
                    term(
                        found,
                        block,
                        Operator::Hypothesis,
                        seen,
                        Edit::Hypothesis { number },
                    );
                }
            }
            // A variable with no value: one bound to a constructor needs
            // no branch for the others, which do not fit it, and so does
            // one a branch around refines to a constructor.
            if default.is_none()
                && let Some(
                    scrutinee @ Entry {
                        held: Some((type_, _)),
                        value: None,
                        ..
                    },
                ) = seen.scrutinee
                && let Some((other, former, parameters, binders)) = former_of(block, type_)
                && parameters == binders
                && other.constructors(former).len() == branches.len()
                && !may_refine(block, &seen.refining, &scrutinee)
            {
                for (number, _) in branches.iter() {
                    term(
                        found,
                        block,
                        Operator::DropBranch,
                        seen,
                        Edit::DropBranch { number },
                    );
                }
            }
            if seen.form_respects() {
                term(
                    found,
                    block,
                    Operator::DropRespects,
                    seen,
                    Edit::DropRespects,
                );
            } else {
                term(found, block, Operator::Surplus, seen, Edit::SurplusRespects);
            }
        }
        Form::Application {
            function,
            arguments,
        } => {
            let formers: Vec<Option<(usize, Member)>> = arguments
                .iter()
                .map(|argument| constructor_of(block, argument))
                .collect();
            for left in 0..formers.len() {
                for right in left + 1..formers.len() {
                    if let (Some(a), Some(b)) = (formers[left], formers[right])
                        && a != b
                    {
                        term(
                            found,
                            block,
                            Operator::Swap,
                            seen,
                            Edit::Swap { left, right },
                        );
                    }
                }
            }
            if arguments.len() == 2
                && matches!(block.form(function), Form::Mention(target, _)
                    if resolve(block, target)
                        .is_some_and(|(other, member)| other.known(member) == Some(Known::Held)))
            {
                term(found, block, Operator::Unheld, seen, Edit::Unheld);
            }
            fuel(
                block,
                seen,
                function,
                &arguments.iter().collect::<Vec<_>>(),
                members,
            );
            if !arguments.is_empty() {
                term(
                    found,
                    block,
                    Operator::DropArgument,
                    seen,
                    Edit::DropArgument(arguments.len() - 1),
                );
            }
            double_look(
                block,
                seen,
                function,
                &arguments.iter().collect::<Vec<_>>(),
                found,
            );
            let counted_here = seen.runs && is_counted_place(block, seen);
            if counted_here {
                doubled(block, seen, function, arguments.len(), found);
                collapsed(block, seen, function, arguments.len(), found);
            }
            if let Form::Mention(target, _) = block.form(function) {
                if counted_here
                    && let Target::Own(callee) = target
                    && seen.member != Some(callee)
                    && gives_at_run(block, callee)
                {
                    members.erased.insert(callee);
                }
                if seen.runs
                    && let Some(member) = seen.member
                    && resolve(block, target).is_some_and(|(other, callee)| {
                        other.acts(callee).is_some_and(Acts::is_action)
                    })
                {
                    members.erased.insert(member);
                }
            }
        }
        Form::Mention(target, _) => {
            if let Some(former) = seen.in_field
                && target == Target::Own(former)
                && !seen.in_unused
            {
                term(found, block, Operator::Negative, seen, Edit::Negative);
            }
            if let Some(former) = seen.in_constructor
                && seen.in_field.is_none()
                && target == Target::Own(former)
            {
                term(
                    found,
                    block,
                    Operator::ConstructorResult,
                    seen,
                    Edit::Other(Other::PoisonType),
                );
            }
            if !seen.in_type
                && let Some((other, member)) = resolve(block, target)
                && let Some(Declaration::Constructor { type_, .. }) = other.declaration(member)
                && !matches!(other.form(type_), Form::FunctionType { .. })
            {
                term(found, block, Operator::Lambda, seen, Edit::Lambda);
            }
        }
        Form::Sequence { statements, .. } => {
            let mut takes = false;
            // The cells of a `.Sequential(cells)` invariant opened here,
            // written as a list, and whether a statement here calls a
            // sequential instruction.
            let (mut cells, mut sequential) = (None, false);
            for (statement, form) in statements.iter().enumerate() {
                let value = match form {
                    SequenceStatement::Bind { value, .. }
                    | SequenceStatement::Open { value, .. }
                    | SequenceStatement::Take { value, .. } => Some(value),
                    SequenceStatement::Join { .. } => None,
                };
                let kind = value.and_then(|value| opened_kind(block, value));
                if let Some((2, given)) = kind
                    && let Form::Application { arguments, .. } = block.form(given)
                    && let Some(list) = arguments.iter().next()
                    && matches!(block.form(list), Form::List { .. })
                {
                    cells = Some(list);
                }
                sequential |= value.is_some_and(|value| {
                    head(block, value).is_some_and(|(other, member)| {
                        matches!(
                            other.known(member),
                            Some(Known::Instruction(
                                luminus_terms::Instruction::Sequential { .. }
                            ))
                        )
                    })
                });
                if seen.runs && kind.is_some_and(|(number, _)| number != 1) {
                    term(
                        found,
                        block,
                        Operator::StepWhereOpened,
                        seen,
                        Edit::StepBefore { statement },
                    );
                }
                match form {
                    SequenceStatement::Take { others, .. } => {
                        takes = true;
                        term(
                            found,
                            block,
                            Operator::TakeType,
                            seen,
                            Edit::TakeType { statement },
                        );
                        for (to, _) in others.iter() {
                            term(
                                found,
                                block,
                                Operator::TakeConstructor,
                                seen,
                                Edit::TakeConstructor { statement, to },
                            );
                        }
                    }
                    SequenceStatement::Open { .. } => {
                        term(
                            found,
                            block,
                            Operator::OpenToTake,
                            seen,
                            Edit::OpenToTake { statement },
                        );
                    }
                    SequenceStatement::Bind { .. } => {
                        term(
                            found,
                            block,
                            Operator::BindType,
                            seen,
                            Edit::BindType { statement },
                        );
                    }
                    // A label's body is the rest of its sequence, which no
                    // list is stated of.
                    SequenceStatement::Join { ends, type_, .. } => {
                        if !matches!(
                            ends,
                            luminus_terms::Ends::Order(&[]) | luminus_terms::Ends::Rest(_)
                        ) {
                            term(
                                found,
                                block,
                                Operator::JoinOrder,
                                seen,
                                Edit::JoinOrder { statement },
                            );
                        }
                        if matches!(ends, luminus_terms::Ends::Waits { .. }) {
                            term(
                                found,
                                block,
                                Operator::JoinWaits,
                                seen,
                                Edit::JoinWaits { statement },
                            );
                        }
                        if !matches!(ends, luminus_terms::Ends::Rest(_))
                            && let Form::FunctionType { binders, .. } = block.form(type_)
                            && let Some(binder) =
                                (0..binders.len()).find(|&binder| !binders.get(binder).constant)
                        {
                            term(
                                found,
                                block,
                                Operator::JoinKey,
                                seen,
                                Edit::JoinKey { statement, binder },
                            );
                        }
                        if !matches!(ends, luminus_terms::Ends::Rest(_))
                            && let Form::FunctionType { binders, .. } = block.form(type_)
                            && let Some((binder, argument, former)) = opened_natural(block, binders)
                        {
                            term(
                                found,
                                block,
                                Operator::JoinSuccessor,
                                seen,
                                Edit::JoinSuccessor {
                                    statement,
                                    binder,
                                    argument,
                                    former,
                                },
                            );
                        }
                    }
                }
            }
            if let Some(list) = cells
                && sequential
            {
                members.cells.insert(list);
            }
            if takes && !seen.in_type {
                term(found, block, Operator::Applied, seen, Edit::Applied);
            }
        }
        Form::Number { type_, .. } => {
            term(found, block, Operator::NumberType, seen, Edit::NumberType);
            if let Form::Application { function, .. } = block.form(type_)
                && let Form::Mention(target, _) = block.form(function)
                && resolve(block, target).is_some_and(|(other, member)| {
                    matches!(other.known(member), Some(Known::FixedInteger { .. }))
                })
            {
                term(found, block, Operator::Huge, seen, Edit::Huge);
            }
        }
        Form::Offset { .. }
        | Form::List { .. }
        | Form::Primitive {
            primitive: Primitive::Array { .. },
            ..
        } => {
            term(found, block, Operator::NumberType, seen, Edit::NumberType);
        }
        Form::Variable(_) => variable(block, seen, found, members),
        // A decided hole with no certificate is a judgment read off a
        // type, whose evidence is the facts it holds: the binders of its
        // goal past its locals.
        Form::Decided {
            goal,
            locals,
            certificate: [],
        } => {
            if hypotheses_of(block, goal, locals) > 0 {
                term(found, block, Operator::Fact, seen, Edit::FewerFacts);
                term(
                    found,
                    block,
                    Operator::Surplus,
                    seen,
                    Edit::SurplusHypothesis,
                );
            }
        }
        Form::Decided { .. } => {
            term(
                found,
                block,
                Operator::Certificate,
                seen,
                Edit::ShorterCertificate,
            );
            term(found, block, Operator::Surplus, seen, Edit::SurplusStep);
            term(
                found,
                block,
                Operator::Surplus,
                seen,
                Edit::SurplusHypothesis,
            );
        }
        Form::Sort(..)
        | Form::FunctionType { .. }
        | Form::Function {
            kind: Kinded::Waits(_),
            ..
        }
        | Form::TupleType { .. }
        | Form::Tuple { .. }
        | Form::Projection { .. }
        | Form::Primitive { .. }
        | Form::Cast { .. }
        | Form::Ap { .. }
        | Form::Unknown { .. } => {}
    }
    if seen.binder.is_some()
        && let Some(former) = seen.in_field
        && sort_class(block, former) == Some(Class::Proposition)
    {
        term(
            found,
            block,
            Operator::FieldNotObjective,
            seen,
            Edit::Other(Other::PoisonType),
        );
    }
    if let (
        Form::Function {
            kind: Kinded::Is(Kind::Runs),
            ..
        },
        Some(member),
    ) = (seen.form, seen.member)
        && seen.lambdas >= 1
        && !seen.join
        && !seen.in_type
    {
        members.lambdas.insert(member);
    }
    if members.cells.contains(&seen.term)
        && let (Some(member), Some(binders)) = (seen.member, seen.lists.clone())
    {
        found.push(Mutant {
            operator: Operator::EmptyCells,
            kind: None,
            change: Change::NoItemsOf { member, binders },
        });
    }
    if seen.root && seen.in_constructor.is_some() {
        members.constructor_type = Some(seen.at);
    }
    if let Some((place, mark)) = seen.binder
        && let Some(former) = seen.in_field
        && seen.parent.is_some()
        && seen.parent == members.constructor_type
        && place >= parameters_of(block, former)
        && mark != Some(Class::Ghost)
        && sort_class(block, former) != Some(Class::Proposition)
    {
        term(
            found,
            block,
            Operator::FieldOfItsThread,
            seen,
            Edit::Other(Other::OfItsThread),
        );
    }
}

/// How many parameters a former of the block has: the binders of its
/// declared type.
fn parameters_of(block: &Block, former: Member) -> usize {
    let Some(declaration) = block.declaration(former) else {
        return 0;
    };
    match block.form(declaration.type_()) {
        Form::FunctionType { binders, .. } => binders.len(),
        _ => 0,
    }
}

/// At the value of a definition whose type is a sort with a site, or a
/// function type whose result is one and whose value is a function of as
/// many binders: that sort, as the value or as the body of the function.
fn own_sort(block: &Block, seen: &Seen<'_>) -> Option<Edit> {
    let member = seen.member?;
    let Some(Declaration::Definition { type_, body }) = block.declaration(member) else {
        return None;
    };
    if seen.term != body || seen.parent.is_some() || seen.in_type {
        return None;
    }
    let sort = match (block.form(type_), seen.form) {
        (Form::Sort(..), _) => type_,
        (
            Form::FunctionType {
                binders, result, ..
            },
            Form::Function { binders: taken, .. },
        ) if binders.len() == taken.len() => result,
        _ => return None,
    };
    match block.form(sort) {
        Form::Sort(class, Some(site)) => Some(Edit::OwnSort { class, site }),
        _ => None,
    }
}

/// The mutants at the declared type of a member.
fn roots(
    block: &Block,
    seen: &Seen<'_>,
    member: Member,
    found: &mut Vec<Mutant>,
    members: &mut Members,
) {
    if member.index() == 0
        && let Some(last) = block.members().last()
        && last != member
    {
        term(found, block, Operator::Undeclared, seen, Edit::Own(last));
    }
    match (block.declaration(member), seen.form) {
        (Some(Declaration::External { .. }), Form::Sort(Some(_), _)) => {
            term(
                found,
                block,
                Operator::BareType,
                seen,
                Edit::SortClass(None),
            );
        }
        (Some(Declaration::External { mark, .. }), Form::Mention(..))
            if mark != Some(Class::Ghost) =>
        {
            term(
                found,
                block,
                Operator::DeclaredOnce,
                seen,
                Edit::Other(Other::Once),
            );
        }
        (
            Some(Declaration::Definition { .. }),
            Form::FunctionType {
                kind: Kinded::Is(Kind::Runs),
                binders,
                ..
            },
        ) => {
            for binder in 0..binders.len() {
                let written = binders.get(binder);
                if written.mark.is_none()
                    && !written.constant
                    && written.default == luminus_terms::Default::Written
                    && block.free_range(written.type_) == 0
                    && holds_at_run(block, written.type_)
                {
                    term(
                        found,
                        block,
                        Operator::Default,
                        seen,
                        Edit::Default { binder },
                    );
                }
                if written.mark.is_none()
                    && !written.constant
                    && block.free_range(written.type_) == 0
                    && holds_at_run(block, written.type_)
                {
                    members.unlaid.insert((member, binder));
                }
            }
        }
        _ => {}
    }
}

/// The mutants at a variable.
fn variable(block: &Block, seen: &Seen<'_>, found: &mut Vec<Mutant>, members: &mut Members) {
    let Some(variable) = &seen.variable else {
        return;
    };
    if seen.in_type || !seen.runs {
        return;
    }
    term(found, block, Operator::Tupled, seen, Edit::Tupled);
    if let (Some(member), Some((origin, from)), Some((callee, position))) =
        (seen.member, variable.entry.origin, seen.argument_of)
        && origin == member
        && let Form::Mention(Target::Own(called), _) = block.form(callee)
        && called == member
        && binder_of_a_sort(block, member, from)
        && binder_of_a_sort(block, member, position)
    {
        term(found, block, Operator::Grown, seen, Edit::Grown);
    }
    if let Some(origin) = variable.entry.origin
        && let Some((type_, None)) = variable.entry.declared
        && stated_once(block, type_)
        && let Some((callee, position)) = seen.argument_of
        && let Some((binders, _)) = tracked_binders(block, callee)
        && binders
            .get(position)
            .is_some_and(|&(mark, _)| mark != Some(Class::Ghost))
        && !is_key(block, origin.0, origin.1)
    {
        members.unheld.insert(origin);
    }
    let counted = is_counted_place(block, seen) && seen.argument_of.is_some();
    if counted
        && let Some(origin) = variable.entry.origin
        && let Some((type_, mark)) = variable.entry.held
        && mark != Some(Class::Ghost)
        && holds_at_run(block, type_)
    {
        members.ghost.insert(origin);
    }
    if counted
        && let Some(origin) = variable.entry.origin
        && let Some((callee, position)) = seen.argument_of
        && let Some((binders, other)) = callee_binders(block, callee)
        && let Some((None, Some(type_))) = binders.get(position).copied()
        && let Some((head_block, head_member)) = head(other, type_)
        && let Some(class) = sort_class(head_block, head_member)
    {
        members.given.insert((origin.0, origin.1, class));
    }
    if counted
        && let Some((value, _)) = variable.entry.value
        && let Form::Application { function, .. } = block.form(value)
        && let Form::Mention(target, _) = block.form(function)
        && resolve(block, target)
            .is_some_and(|(other, member)| other.acts(member).is_some_and(Acts::is_action))
    {
        term(found, block, Operator::Inline, seen, Edit::Inline);
    }
    let Some((type_, mark)) = variable.entry.held else {
        return;
    };
    if mark == Some(Class::Ghost) {
        return;
    }
    for (index, near) in &variable.near {
        let Some((other_type, other_mark)) = near.held else {
            continue;
        };
        if other_type.structure() != type_.structure()
            || other_mark == Some(Class::Ghost)
            || near.value.is_some()
        {
            continue;
        }
        if counted && stated_once(block, type_) && variable.entry.value.is_none() {
            term(
                found,
                block,
                Operator::Exchange,
                seen,
                Edit::Variable(*index),
            );
        }
        // Bound by the innermost lambda, and the other around it, which
        // no branch around refines: one refined to a constructor is read
        // through it, and one of no field holds no value to capture.
        if seen.lambdas >= 2
            && holds_at_run(block, other_type)
            && variable.entry.lambdas + 1 == seen.lambdas
            && near.lambdas + 1 < seen.lambdas
            && !may_refine(block, &seen.refining, near)
        {
            term(
                found,
                block,
                Operator::Capture,
                seen,
                Edit::Variable(*index),
            );
        }
    }
}

/// Whether an occurrence stands where its value is counted: as an
/// argument, the callee is a member whose type is a function that runs
/// and whose binder there is not held `ghost`; otherwise it is no
/// argument.
/// How many hypotheses a decided hole holds: the binders of its goal past
/// its locals.
fn hypotheses_of(block: &Block, goal: Term, locals: u32) -> usize {
    match block.form(goal) {
        Form::FunctionType { binders, .. } => binders.len().saturating_sub(locals as usize),
        _ => 0,
    }
}

fn is_counted_place(block: &Block, seen: &Seen<'_>) -> bool {
    let Some((callee, position)) = seen.argument_of else {
        return true;
    };
    let Some((binders, _)) = callee_binders(block, callee) else {
        return false;
    };
    // A parameter of a constructor's former is given where nothing runs:
    // the value holds its fields alone; and a field of a constructor of
    // a `ghost type`, as `.Initialized(v)` of a `Content`, is erased.
    if let Form::Mention(target, _) = block.form(callee)
        && let Some((other, member)) = resolve(block, target)
        && let Some(Declaration::Constructor { former, .. }) = other.declaration(member)
        && let Some(Declaration::Former { parameters, .. }) = other.declaration(former)
        && ((position as u32) < parameters
            || matches!(
                sort_class(other, former),
                Some(Class::Ghost | Class::Proposition)
            ))
    {
        return false;
    }
    position < binders.len() && binders[position].0 != Some(Class::Ghost)
}

/// The mark of a binder and its type, where the type is closed.
type Held = (Option<Class>, Option<Term>);

/// The marks and the closed types of the binders of a member called,
/// where its type is a function that runs, and the block of the member;
/// none otherwise.
fn callee_binders(block: &Block, callee: Term) -> Option<(Vec<Held>, &Block)> {
    let Form::Mention(target, _) = block.form(callee) else {
        return None;
    };
    let (other, member) = resolve(block, target)?;
    let declaration = other.declaration(member)?;
    let Form::FunctionType {
        kind: Kinded::Is(Kind::Runs),
        binders,
        ..
    } = other.form(declaration.type_())
    else {
        return None;
    };
    let binders = (0..binders.len())
        .map(|index| {
            let binder = binders.get(index);
            let closed = (other.free_range(binder.type_) == 0).then_some(binder.type_);
            (binder.mark, closed)
        })
        .collect();
    Some((binders, other))
}

/// Whether the binder at `position` of the declared type of a member, a
/// function type that runs, is of a sort.
fn binder_of_a_sort(block: &Block, member: Member, position: usize) -> bool {
    let Some(declaration) = block.declaration(member) else {
        return false;
    };
    let Form::FunctionType {
        kind: Kinded::Is(Kind::Runs),
        binders,
        ..
    } = block.form(declaration.type_())
    else {
        return false;
    };
    position < binders.len() && matches!(block.form(binders.get(position).type_), Form::Sort(..))
}

/// The former of the constructor an argument mentions, by the address of
/// its block.
fn constructor_of(block: &Block, argument: Term) -> Option<(usize, Member)> {
    let Form::Mention(target, _) = block.form(argument) else {
        return None;
    };
    let (other, member) = resolve(block, target)?;
    match other.declaration(member)? {
        Declaration::Constructor { former, .. } => {
            Some((std::ptr::from_ref(other) as usize, former))
        }
        _ => None,
    }
}

/// A variable of a type used once, given again where the callee counts
/// it: the two binders are of one closed type, which the variable is of
/// since the call stood. Two types are compared by their structure,
/// which leaves out the sites of their mentions.
fn doubled(block: &Block, seen: &Seen<'_>, function: Term, count: usize, found: &mut Vec<Mutant>) {
    let Some((binders, _)) = callee_binders(block, function) else {
        return;
    };
    if binders.len() != count {
        return;
    }
    let counted = |position: usize| binders[position].0 != Some(Class::Ghost);
    for from in 0..count {
        let Some(Some((type_, mark))) = seen.held.get(from) else {
            continue;
        };
        if *mark == Some(Class::Ghost) || !stated_once(block, *type_) || !counted(from) {
            continue;
        }
        for to in 0..count {
            if to != from
                && counted(to)
                && let (Some(to_type), Some(from_type)) = (binders[to].1, binders[from].1)
                && to_type.structure() == from_type.structure()
            {
                term(
                    found,
                    block,
                    Operator::Double,
                    seen,
                    Edit::Double { from, to },
                );
            }
        }
    }
}

/// The mark and the type as written of each binder of a function type.
type Binders = Vec<(Option<Class>, Term)>;

/// The marks and the types as written of the binders of a member called
/// whose type is a tracked function, and the block of the member.
fn tracked_binders(block: &Block, callee: Term) -> Option<(Binders, &Block)> {
    let Form::Mention(target, _) = block.form(callee) else {
        return None;
    };
    let (other, member) = resolve(block, target)?;
    let declaration = other.declaration(member)?;
    let Form::FunctionType {
        kind: Kinded::Is(Kind::Tracked),
        binders,
        ..
    } = other.form(declaration.type_())
    else {
        return None;
    };
    let binders = (0..binders.len())
        .map(|index| {
            let binder = binders.get(index);
            (binder.mark, binder.type_)
        })
        .collect();
    Some((binders, other))
}

/// A call of a tracked function given, at a binder that takes a token,
/// the variable it gives at another (`Operator::DoubleLook`).
fn double_look(
    block: &Block,
    seen: &Seen<'_>,
    function: Term,
    arguments: &[Term],
    found: &mut Vec<Mutant>,
) {
    let Some((binders, other)) = tracked_binders(block, function) else {
        return;
    };
    if binders.len() != arguments.len() {
        return;
    }
    let takes = |position: usize| {
        let (mark, type_) = binders[position];
        mark != Some(Class::Ghost)
            && stated_once(other, type_)
            && matches!(block.form(arguments[position]), Form::Variable(..))
    };
    for from in 0..arguments.len() {
        if !takes(from) {
            continue;
        }
        for to in 0..arguments.len() {
            if to != from && takes(to) {
                term(
                    found,
                    block,
                    Operator::DoubleLook,
                    seen,
                    Edit::Double { from, to },
                );
            }
        }
    }
}

/// A call that is one of its arguments alone, where the callee's result
/// is of the closed type of that binder and another argument is a
/// variable of a type used once, given to a counted binder.
fn collapsed(
    block: &Block,
    seen: &Seen<'_>,
    function: Term,
    count: usize,
    found: &mut Vec<Mutant>,
) {
    let Some((binders, callee)) = callee_binders(block, function) else {
        return;
    };
    let Form::Mention(target, _) = block.form(function) else {
        return;
    };
    let Some((_, member)) = resolve(block, target) else {
        return;
    };
    let Some(declaration) = callee.declaration(member) else {
        return;
    };
    let Form::FunctionType { result, .. } = callee.form(declaration.type_()) else {
        return;
    };
    if binders.len() != count || callee.free_range(result) != 0 {
        return;
    }
    let dropped = (0..count).any(|position| {
        binders[position].0 != Some(Class::Ghost)
            && matches!(seen.held.get(position), Some(Some((type_, mark)))
                if *mark != Some(Class::Ghost) && stated_once(block, *type_))
    });
    for kept in 0..count {
        let Some(type_) = binders[kept].1 else {
            continue;
        };
        let others = (0..count)
            .filter(|position| *position != kept)
            .any(|position| {
                binders[position].0 != Some(Class::Ghost)
                    && matches!(seen.held.get(position), Some(Some((type_, mark)))
                    if *mark != Some(Class::Ghost) && stated_once(block, *type_))
            });
        if dropped && others && type_.structure() == result.structure() {
            term(found, block, Operator::Collapse, seen, Edit::Collapse(kept));
        }
    }
}

/// The member a closed type mentions at its head.
fn head(block: &Block, type_: Term) -> Option<(&Block, Member)> {
    let head = match block.form(type_) {
        Form::Application { function, .. } => function,
        _ => type_,
    };
    let Form::Mention(target, _) = block.form(head) else {
        return None;
    };
    resolve(block, target)
}

/// A mark that holds a value of `type_` otherwise than `mark` does at
/// some instance, or that the type cannot have. `linear` holds a `free`
/// value once and stands on no type out of the program; `ghost` holds
/// any value used once or in the program otherwise. A binder with no mark
/// takes `ghost` where its type is stated used once or in the program,
/// and `linear` where it is stated `ghost` or a proposition. Where no
/// class is stated, no one mark changes every class (`ghost` none on a
/// `ghost` type, `linear` none on a `linear` one), so there is none.
fn other_holding(block: &Block, mark: Option<Class>, type_: Term) -> Option<Class> {
    match mark {
        Some(Class::Ghost | Class::Tracked | Class::Proposition) => Some(Class::Linear),
        Some(Class::Free | Class::Linear) => Some(Class::Ghost),
        None => match head(block, type_).and_then(|(other, member)| sort_class(other, member))? {
            Class::Free | Class::Linear | Class::Tracked => Some(Class::Ghost),
            Class::Ghost | Class::Proposition => Some(Class::Linear),
        },
    }
}

/// The former a closed type is of, with its block, its parameters and
/// its binders.
/// Whether a branch around may refine the binder of a variable: one on
/// that variable, or on what is no variable, a variable with a value or a
/// variable of a type with an index, whose unification may define
/// another.
fn may_refine(block: &Block, refining: &[Option<Entry>], variable: &Entry) -> bool {
    refining.iter().any(|refines| match refines {
        None => true,
        Some(other) if other.same_binder(variable) || other.value.is_some() => true,
        Some(Entry {
            held: Some((type_, _)),
            ..
        }) => {
            former_of(block, *type_).is_none_or(|(_, _, parameters, binders)| parameters != binders)
        }
        Some(_) => true,
    })
}

fn former_of(block: &Block, type_: Term) -> Option<(&Block, Member, u32, u32)> {
    let (other, member) = head(block, type_)?;
    let Some(Declaration::Former {
        type_, parameters, ..
    }) = other.declaration(member)
    else {
        return None;
    };
    let binders = match other.form(type_) {
        Form::FunctionType { binders, .. } => binders.len() as u32,
        _ => 0,
    };
    Some((other, member, parameters, binders))
}

/// The class the sort of a member's declared type states, past every
/// binder.
fn sort_class(block: &Block, member: Member) -> Option<Class> {
    // An `Array` has the class of what it holds, which its declaration
    // does not state (`language/memory.md`, Arrays).
    if matches!(
        block.known(member),
        Some(luminus_terms::Known::Former {
            table: Some(luminus_terms::Table::Array),
            ..
        })
    ) {
        return None;
    }
    let mut result = block.declaration(member)?.type_();
    while let Form::FunctionType { result: inner, .. } = block.form(result) {
        result = inner;
    }
    match block.form(result) {
        Form::Sort(class, _) => class,
        _ => None,
    }
}

/// Whether a closed type's values exist where code runs: its head is a
/// former or a declared member stated `free` or `linear`. A `type` of no
/// class stated may be erased.
fn holds_at_run(block: &Block, type_: Term) -> bool {
    let Some((other, member)) = head(block, type_) else {
        return false;
    };
    matches!(
        other.declaration(member),
        Some(Declaration::Former { .. } | Declaration::External { .. })
    ) && matches!(sort_class(other, member), Some(Class::Free | Class::Linear))
}

/// Whether a definition of the block is a function that runs whose
/// result, a closed type, holds values where code runs.
fn gives_at_run(block: &Block, member: Member) -> bool {
    let Some(Declaration::Definition { type_, .. }) = block.declaration(member) else {
        return false;
    };
    let Form::FunctionType {
        kind: Kinded::Is(Kind::Runs),
        result,
        ..
    } = block.form(type_)
    else {
        return false;
    };
    block.free_range(result) == 0 && holds_at_run(block, result)
}

/// Whether a closed type is of a member whose declared sort is stated
/// used once.
fn stated_once(block: &Block, type_: Term) -> bool {
    let Some((other, member)) = head(block, type_) else {
        return false;
    };
    matches!(
        other.declaration(member),
        Some(Declaration::Former { .. } | Declaration::External { .. })
    ) && matches!(
        sort_class(other, member),
        Some(Class::Linear | Class::Tracked)
    )
}

/// The changes to the mark of a binder of a definition, with their
/// licences: the definition's type is a function type that runs and its
/// body a function, and the binder's type is closed.
fn marks(
    block: &Block,
    given: &BTreeSet<(Member, usize, Class)>,
) -> Vec<(Member, usize, Operator, Option<Class>)> {
    let mut found = Vec::new();
    for member in block.members() {
        let Some(Declaration::Definition { type_, body }) = block.declaration(member) else {
            continue;
        };
        let (
            Form::FunctionType {
                kind: Kinded::Is(Kind::Runs),
                binders,
                ..
            },
            Form::Function { .. },
        ) = (block.form(type_), block.form(body))
        else {
            continue;
        };
        for binder in 0..binders.len() {
            let written = binders.get(binder);
            if block.free_range(written.type_) != 0 {
                continue;
            }
            let class =
                head(block, written.type_).and_then(|(other, member)| sort_class(other, member));
            let once = matches!(class, Some(Class::Linear | Class::Tracked));
            let gives = |to: Class| given.contains(&(member, binder, to));
            match written.mark {
                None if once => {
                    found.push((member, binder, Operator::MarkFree, Some(Class::Free)));
                }
                _ => {}
            }
            if written.mark.is_none()
                && class == Some(Class::Linear)
                && (gives(Class::Linear) || gives(Class::Free))
            {
                found.push((member, binder, Operator::MarkTracked, Some(Class::Tracked)));
            }
            if written.mark.is_none()
                && !written.constant
                && class == Some(Class::Free)
                && gives(Class::Free)
            {
                found.push((member, binder, Operator::MarkLinear, Some(Class::Linear)));
            }
            if written.mark == Some(Class::Ghost) && once {
                found.push((member, binder, Operator::Unghost, None));
            }
        }
    }
    found
}

/// The mutants of what a block states of a member.
fn stated(block: &Block, member: Member, found: &mut Vec<Mutant>) {
    let push = |found: &mut Vec<Mutant>, operator, change| {
        found.push(Mutant {
            operator,
            kind: None,
            change,
        });
    };
    match block.declaration(member) {
        Some(Declaration::Definition { type_, .. }) => {
            let acts = match block.acts(member).unwrap_or_default() {
                Acts::No => Acts::Yes {
                    rank: std::num::NonZeroU32::MIN,
                },
                Acts::Yes { .. } => Acts::No,
            };
            push(found, Operator::Acts, Change::Acts(member, acts));
            if block
                .termination(member)
                .is_some_and(|termination| !termination.order.is_empty())
            {
                push(
                    found,
                    Operator::Order,
                    Change::Order(member, Box::default()),
                );
            }
            let holds = block
                .termination(member)
                .map_or(0, |termination| termination.holds.len());
            for place in 0..holds {
                push(found, Operator::Ends, Change::Ends(member, place));
            }
            if !block.gives_proof(member) && gives_natural(block, type_) {
                push(found, Operator::GivesProof, Change::GivesProof(member));
            }
        }
        Some(Declaration::External { type_, .. }) => {
            if !block.gives_proof(member) && gives_natural(block, type_) {
                push(found, Operator::GivesProof, Change::GivesProof(member));
            }
            let binders = match block.form(type_) {
                Form::FunctionType { binders, .. } => binders.len() as u32,
                _ => 0,
            };
            if binders < luminus_terms::Polarities::BINDERS {
                push(found, Operator::Polarity, Change::Polarity(member, binders));
            }
        }
        Some(Declaration::Former { type_, .. }) => {
            let known = match block.known(member) {
                Some(Known::Unit) => Some(Known::Empty),
                Some(Known::Empty) => Some(Known::Unit),
                None if block.constructors(member).len() >= 2 => Some(Known::Unit),
                _ => None,
            };
            if let Some(known) = known {
                push(found, Operator::Known, Change::Known(member, Some(known)));
            }
            let binders = match block.form(type_) {
                Form::FunctionType { binders, .. } => binders.len() as u32,
                _ => 0,
            };
            push(
                found,
                Operator::Parameters,
                Change::Parameters(member, binders + 1),
            );
        }
        Some(Declaration::Constructor { .. } | Declaration::Declared { .. }) | None => {}
    }
    if member.index() == 0 {
        push(found, Operator::OwnRule, Change::OwnRule(member));
    }
}

/// Whether a definition is a function that counts its binders, one of
/// which is not held `ghost`, is no key and is of a type stated used
/// once, and none of which may be of a type no value builds: given the
/// value of `Unit`, it ends no path, and leaves that binder unused. A
/// binder of a type no value builds would end every path, and excuse it
/// (theory.md, rule 5).
fn leaves_once(block: &Block, member: Member) -> bool {
    let Some(Declaration::Definition { type_, body }) = block.declaration(member) else {
        return false;
    };
    let (Form::FunctionType { kind, binders, .. }, Form::Function { .. }) =
        (block.form(type_), block.form(body))
    else {
        return false;
    };
    matches!(kind, Kinded::Is(Kind::Runs | Kind::Tracked))
        && (0..binders.len())
            .all(|index| !may_be_unbuilt(block, binders.get(index).type_, &mut Vec::new()))
        && (0..binders.len()).any(|index| {
            let binder = binders.get(index);
            binder.mark.is_none()
                && !binder.constant
                && block.free_range(binder.type_) == 0
                && stated_once(block, binder.type_)
        })
}

/// Where a term is a call that gives an `Opened` (`Known::Opened`) to a
/// binder of its callee, and the kind of the invariant the `Opened`
/// states is an argument of the call written as a constructor of its
/// kind: the number of that constructor, `.Local` the second and
/// `.Sequential(cells)` the third, and the argument. The invariant is
/// open until the call (`language/concurrency.md`, Invariants).
fn opened_kind(block: &Block, value: Term) -> Option<(usize, Term)> {
    let Form::Application {
        function,
        arguments,
    } = block.form(value)
    else {
        return None;
    };
    let Form::Mention(target, _) = block.form(function) else {
        return None;
    };
    let (callee, member) = resolve(block, target)?;
    let declaration = callee.declaration(member)?;
    let Form::FunctionType { binders, .. } = callee.form(declaration.type_()) else {
        return None;
    };
    (0..binders.len()).find_map(|position| {
        let type_ = binders.get(position).type_;
        let Form::Application {
            function: former,
            arguments: stated,
        } = callee.form(type_)
        else {
            return None;
        };
        let Form::Mention(opened, _) = callee.form(former) else {
            return None;
        };
        if !resolve(callee, opened)
            .is_some_and(|(other, member)| other.known(member) == Some(Known::Opened))
        {
            return None;
        }
        // The kind is a binder of the callee before this one, given by the
        // call.
        let Some(Form::Variable(index)) = stated.iter().nth(1).map(|kind| callee.form(kind)) else {
            return None;
        };
        let given = (position as u32)
            .checked_sub(index + 1)
            .and_then(|at| arguments.iter().nth(at as usize))?;
        let (of, constructor) = head(block, given)?;
        let Some(Declaration::Constructor { former, .. }) = of.declaration(constructor) else {
            return None;
        };
        let number = of
            .constructors(former)
            .iter()
            .position(|&each| each == constructor)?;
        Some((number, given))
    })
}

/// Whether a type may be one no value builds: a `type` each of whose
/// constructors has a field of such a type (theory.md, rule 5), read
/// through the head of each type, and a `type` met again on the way.
/// Every other type is one a value builds. It may say yes where the
/// kernel builds one, never no where it builds none.
fn may_be_unbuilt(block: &Block, type_: Term, seen: &mut Vec<(*const Block, Member)>) -> bool {
    let Some((other, former)) = head(block, type_) else {
        return false;
    };
    let Some(Declaration::Former {
        type_: declared, ..
    }) = other.declaration(former)
    else {
        return false;
    };
    let key = (std::ptr::from_ref(other), former);
    if seen.contains(&key) {
        return true;
    }
    seen.push(key);
    let parameters = match other.form(declared) {
        Form::FunctionType { binders, .. } => binders.len(),
        _ => 0,
    };
    let unbuilt = other.constructors(former).iter().all(|&constructor| {
        let Some(declaration) = other.declaration(constructor) else {
            return false;
        };
        let Form::FunctionType { binders, .. } = other.form(declaration.type_()) else {
            return false;
        };
        (parameters..binders.len())
            .any(|field| may_be_unbuilt(other, binders.get(field).type_, seen))
    });
    seen.pop();
    unbuilt
}

/// Whether the result of a type, past every binder, is the `Natural`.
fn gives_natural(block: &Block, type_: Term) -> bool {
    let mut result = type_;
    while let Form::FunctionType { result: inner, .. } = block.form(result) {
        result = inner;
    }
    let Form::Mention(target, _) = block.form(result) else {
        return false;
    };
    resolve(block, target)
        .is_some_and(|(other, member)| other.known(member) == Some(Known::Natural))
}

/// The member stated `Unit` among blocks, to write a hypothesis with.
pub fn unit_of(blocks: &[Arc<Block>]) -> Option<(Arc<Block>, Member)> {
    blocks.iter().find_map(|block| {
        block
            .members()
            .find(|member| block.known(*member) == Some(Known::Unit))
            .map(|member| (Arc::clone(block), member))
    })
}
