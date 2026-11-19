# Theorem 2 for every rule: rounds kept

`rules/DiamondTasks.v` and `rules/DiamondGroups.v` prove the diamonds for
every rule, rounds in, but where a round is kept as its rule answers
(`Kept`): those cases they take as given. `rules/DiamondRounds.v` states
the six of them and proves them all, with the other step outside the
round or inside it. `rules/Closing.v` gives `ends_alike` from
them, and `ends_alike_unrounded` with nothing taken, since where no
question assumes anything of itself no round is kept.

## A round kept

- `Kept` is `answered` (the round's answer set and its body gone, a
  simple edit), then `keep` of the round into the group around.
- Its layer joins whole there (`kept_fields`: the fields as for a kept
  group), or a join refuses and the attempt around fails (`kept_split`).
  The failure takes the answer with it (`drop_answered_alike`): that case
  is the one of a drop by the body.
- The body answers from the round itself (`decide_main_group`). A task of
  the other step outside the round decides as it did (`grown`). One inside
  it goes on in the group around, or keeps its group with the round gone
  from its chain, and must decide as it did: its reads see at least what
  they saw (the round's provisional facts become visible), its tells are
  judged out to the next round (a refusal there is the conflict the keep
  meets in the other order), and `made_here` and `is_block` read through
  rounds alike (`grown_kept` for a task outside, `views_grow_kept` for one
  inside). So it decides as it did, its effect moved with it
  (`decide_moved`), and a drop it decides is the same drop
  (`resolve_drop_kept_inside`).

## The six cases

A round kept and a trial kept leave the machine alike: one account says
what keeping a group leaves (`kept_as`, DiamondGroups.v), and each case
apart is proved once over it, for both.

- `meet_absorb_kept`, proved: a drop of the attempt around the round, by
  a task outside the round or inside it (`ended_absorbs_kept`).
- `meet_simple_kept`, proved: a simple step outside the round and in a
  group inside it (`simple_kept_alike`), and of a task of the round
  itself (`meet_simple_kept_round`), which goes on in the group around
  with what it makes and opens (`simple_in_kept_as`); its tell there
  joins the round's value in either order (`merged_told`). Inside the
  round, a tell is judged
  as it was (`told_kept_inside`): past a round inside the round nothing
  changes, and with none the task's frame is inside the round, so no
  layer outside it holds the fact. A tell
  into the group the round is kept into meets the keep there: the two
  joins give one value in either order (`merged_comm`), and where one
  order refuses and the other does not, the machine the other order
  reaches is consistent and holds both values, so they join
  (`told_refused`, `joins_refused`). Both refuse only where the tell's
  group is the one the round is kept into, and both drop the attempt
  around it.
- `meet_drop_kept`, proved: a drop of an attempt the round is not in,
  apart from it or inside it (`ended_kept_alike`). What the attempt gives
  back never lands in the round: only a trial gives back, and a trial
  opened in the round would have taken the round's body with it.
- `meet_leave_kept`, proved: a block leaves; its frame is apart from the
  round's, so the two joins never meet.
- `meet_kept_kept`: another round kept. Apart, proved: each joins whole
  after the other (`kept_kept_alike`), or one refuses where it stands and
  its attempt fails in either order (`meet_kept_refused`), or one joins
  after the other in one order only, which the consistent machine past
  both rules out (`kept_joins_after`), or both refuse after the other,
  which happens only where both are kept into one group, and both drop
  the attempt around it. One inside the other, proved
  (`meet_kept_kept_inside`): kept right into the outer round, the three
  layers join in either grouping (`merged_assoc`, `kept_kept_under_as`);
  kept deeper, the two keeps touch apart groups (`kept_kept_nested_as`),
  and each is judged as it was after the other.
- `meet_kept_plan`: a group's step. Apart, proved: the group's step
  leaves the round and its joins as they were (`planned_round`; a group
  kept holds none of the round's facts, `round_apart_layers`), and the
  round kept leaves what the group reads as it was (`kept_kept_for`; a
  round's facts are of no matter to a home it stands outside,
  `layer_irrelevant`, which takes `owned_in_try`). A refusal is a drop
  of the attempt around the round, as for a task's drop. Inside the
  round, proved: the group stays settled with the same plan, since what
  it reads lies in its home, inside the round (`reads_kept`,
  `group_after_kept_inside`); a trial whose frame is outside the round
  cannot be open while the round's body steps (`still_beside_trials`).
  A group kept inside the round meets the round's keep as a round kept
  inside it does (`meet_keep_kept_inside`).
