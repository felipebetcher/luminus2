//! The search for tokens (`language/tokens.md`, The search for tokens).
//!
//! **Where it runs.** A call whose binders it leaves out are a token of
//! one value or a fact (`facts.rs`), and the binders its type reads,
//! gives them last
//! (`luminus_rules`, `Asking::answer_last`, `Check::given_last`): the rule
//! walks the other arguments first, then answers that they are walked
//! (`CallStep::OthersWalked`), where the search runs and writes its moves
//! in front, and then asks each binder given last again. So what a call bound in front gave
//! back is in scope, the token found is a variable written where its
//! binder stood, and the binders its request leaves open are made after
//! the moves, so a move that gives a new value, as `thaw` its part, is in
//! their scope. A request that mentions, in any argument, an unknown that
//! is no open argument of its call, neither a binder it gives last nor
//! what the value it made for one it leaves out holds open
//! (`CallInWork`, `left_out`),
//! waits as an unknown for the end of its statement
//! (`luminus_checker_unification`, `token_requests.rs`,
//! `waits_for_its_statement`; `search/stage.rs`, `token`), where only a token
//! as it stands answers it. A request whose part the deciders
//! cannot compare yet waits with its token, its moves reserved in front
//! and written once what it waited on is solved (`waiting.rs`).
//!
//! **A request** is the type of the binder: a head and its arguments
//! (`Head`, `luminus_checker_unification`, `token_requests.rs`, `headed`). The head is what the type reduces to:
//! a declared former, or a value that does not reduce, a type variable
//! `P`, a spine such as `A.Owned` of a key record `A`, or a `match` that
//! waits on a variable, the arguments being those of its last call; one
//! that opens to such a `match` through a call of a definition,
//! `May(waits, thread)`, is that definition with the call's arguments. A
//! request that waits on an unknown waits for the end of its statement,
//! and one no token answers there is LUS2002 (`stages.rs`, `unanswered`). The search reads three of them by their
//! type in the type of the head, a former's declaration or the type of
//! the spine, with no list of names: the first of type `Pointer(_)` is
//! the address, one of type `Part` the part, one of type `Content(_)` the
//! content. So `Access`, `Allocation`, `Frozen`, `Seen` and `A.Owned` are
//! chosen by their address, and `Stake` by all its arguments. A binder
//! whose type is not known where the call is read, as `inside: P` with
//! `P` fixed by a later argument, is given last too, and searched for
//! where the other arguments ended if its type is then a token's
//! (`requests`). One whose type is headed by a binder the same call gives
//! last, as `give: Give` beside `trade: Trade(Give, Get)`, is not known
//! there either: it waits for the end of its statement, where the token
//! that fixes the binder is written.
//!
//! **Candidates** are the tokens of the scope whose type has that head,
//! each a local or a field at any depth of one held `tracked`
//! (`Check::held_local`, so a field of a value held `tracked` of a
//! `ghost type` is one; `luminus_checker_unification`, `unify.rs`, `Hypotheses`), that no use on the
//! path to here spent
//! (`Check::spent`). A local bound to a value is read through its value.
//!
//! **The answer.** Where the former has an address, the address chooses,
//! unless it is open, as a binder the call leaves out: then it is an open
//! argument as any other, and the candidates that answer must stand at
//! one address (`address.rs`, `at_open_address`). Otherwise
//! each candidate's is the same as the one asked, by conversion then by
//! decided equality, apart, or neither. A budget passed on any candidate
//! keeps the request from being answered (LUS9002); otherwise the pieces
//! proved the same answer, each cast to the address asked, and where none
//! is, one whose decision waits on an unknown makes the request wait for
//! it (`waiting.rs`), one neither the same nor apart is LUS4008, and none
//! at all LUS4018.
//! Where the request fixes its part and exactly one piece at the address
//! holds it, that piece answers alone; otherwise the pieces are joined
//! first, so one token at most answers for an address, and the part
//! asked is then split off it. A former with
//! no address is answered by the one candidate whose arguments the
//! request fixes are proved the same (`same_argument`) and whose
//! arguments it leaves open, wholly or in part, match them as one pattern
//! (`matching`), and several are LUS4020; the unifier then fixes what
//! was open where the token is written at its binder. An argument at a
//! log that the request leaves open as `join(t, u)` is answered by the
//! entries of the candidate's taken `t` off (`luminus_checker_unification`, `log_entries.rs`): the
//! candidate is cast along what the laws show, and what stands in the
//! place of `u` is given the entries, which no comparison of the two
//! indices would fix (`found_for_last`); a candidate whose index does not
//! hold `t` is LUS2001. Every argument a request fixes is compared so, and a token
//! proved the same that does not convert is cast to the request. A
//! content the address chose that is not proved the same is LUS3002. In
//! one call the requests one candidate answers are taken first; then the
//! requests at an address that fix their part take it, and those that
//! leave it open share the token that covers their addresses, a half
//! each, before any move is written (`search_call`, `shared`). Where no
//! token answers and the scope contradicts, the contradiction answers
//! (`Found::Refuted`), and so where a token is in doubt or an address is
//! proved the same by no more than decided equality, which proves any two
//! one there (`language/tokens.md`, Where the hypotheses contradict): no
//! token is taken, and the answer is written at the type of such a token,
//! which fixes what the request leaves open. The contradiction is then
//! left in scope, a statement of `Empty` in front of the statement
//! (`refuted_in_front`), so what follows, in whatever part it stands,
//! reads it in one lookup. A content
//! `.Uninitialized` asked of one of class `free` is forgotten first, and
//! of one used once is LUS4006. Where no access answers a request that
//! leaves its part open, a fact at the address does, of the former the
//! instance of `Freezable` at the request's former names: `thaw` gives an
//! access of some part, and `freeze` takes back what the call gave back
//! where the path closes the scope the thaw stands in (`frozen.rs`). A
//! token with a part, with an address or none, is taken by part of the
//! pieces that answer it (`taken`).
//!
//! **Where the address is read.** An address is read as a root and steps
//! (`luminus_checker_unification`, `addresses.rs`). The candidates at the roots of the class of the
//! address asked answer first, each through the equations in scope that
//! define a root; where none of those answers, every other does. A token
//! above the address asked is cut down to it a step at a time, and pieces
//! below it are mended where their shell is at it, each piece found at its
//! own address (`pieces.rs`; `cut_down`, `mended_at`), or, of an array,
//! where they tile it in order of address (`sliced.rs`, `mended`). A cell
//! a binder of the call asks empty, `content_at(cells, i) ==
//! .Uninitialized`, of a token found, is forgotten first
//! (`emptied_first`). An address that waits on a `match`, as it stands,
//! through an equation in scope or through a token's, is answered under
//! each constructor of the scrutinee, and what the cases find is taken
//! apart in front by a `match` the search writes (`cases.rs`). A token in the
//! content of an access in scope is reached by cutting the access
//! (`opened_content`), and one in a field of a `tracked` value whose type
//! leaves one constructor by its indices by taking the value apart in
//! front (`opened_alone`). A request no token answers is built where its
//! type is a tuple type or leaves one constructor that can be built
//! (`buildable`, `Check::alone`).
//!
//! **Moves.** Each thing the search does to a token is a call through the
//! instance of a trait of `memory.lus` at its former (`Fractional`,
//! `Forgettable`, `Freezable`), bound in front of the statement
//! (`moves.rs`), given each token it moves by its name, so the rules
//! count and types it as any call.
//!
//! **Loops and join points.** A loop and a join point are handed every
//! token the search could take inside (`luminus_checker`, `handed.rs`, `handed_locals`, never
//! the mark of a cell). At a call of a loop, a token a use on the path
//! spent is asked of the search, as a call asks one it leaves out
//! (`carried_operand`), and its exits meet as the ends of a `match` do
//! (`luminus_checker`, `meetings.rs`), so every token it carries comes back out of it but one
//! an exit's value took. A loop that writes a local with an address hands
//! on the value of the cell as an erased binder with no name, before the
//! access, which holds `.Initialized(v)` of it (`with_cells`).
//!
//! The search never goes back: it reads what is in scope, writes each move
//! once and takes the one token that answers, as VeriFast, CN and Steel
//! take the unique match and never backtrack (Jacobs et al., NFM 2011,
//! `assertions.ml`, `consume_chunk_core`; Pulte et al., POPL 2023, 2.5;
//! Fromherz et al., ICFP 2021, 4).
//!
//! **Not written yet: the facts of the tokens.** The six facts of
//! `memory.lus` (`bounded`, `apart`, `held_ranges_do_not_overlap`,
//! `agree`, `below_frozen` and `placed`) of the tokens in scope are
//! hypotheses of a hole only where the hole speaks of what the fact speaks
//! of: `placed` where the goal or a hypothesis not stated of a token
//! mentions `address`, `size`, `align` or `Aligned`; `bounded` and the
//! part of `below_frozen` where it mentions a `Part` or its operations;
//! the others everywhere. A goal that holds an unknown speaks of
//! everything. A fact of two tokens is stated only where a problem of
//! decided arithmetic or of decided equality names what it speaks of in
//! each token: the addresses for `apart`, the starts and counts for
//! `held_ranges_do_not_overlap`, the contents for `agree`; it is not read
//! of two accesses inside two fields of one record, which are apart by
//! their paths. A request at an address that nothing ties to a second
//! token reads no pair. This bounds the cost: a hole reads the facts of
//! the tokens it mentions, so a scope of N tokens adds no fact, and no
//! pair, to a goal that mentions none.
//!
//! Time: for a request, O(the tokens of its former in scope), each one
//! comparison of two addresses and, where conversion does not answer, two
//! decided goals; O(the uses of each local) to tell it is spent; a move
//! is one call.
//!
//! tidy(scope token_roles): the search for tokens
//!
//! tidy(scope ends): the checker, whose every walk ends

// The questions of the head of a value asked as it stands, until this
// crate asks them of `Settled` (`luminus_rules_conversion`, `weak_head.rs`).
// An error here may be a wait: read past only by a way of `Reading`
// (`luminus_checker_state`, `checker.rs`).
#![warn(clippy::disallowed_methods, clippy::let_underscore_must_use)]

pub mod call;
pub mod in_front;
pub mod moves;
pub mod search;
pub mod view;
pub mod waits;
