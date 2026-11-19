# Theorem 2 for every rule: what is left

`rules/DiamondTasks.v` and `rules/DiamondGroups.v` prove the diamonds for
every rule, rounds in, but where a round is kept as its rule answers
(`Kept`): those cases they take as given. `rules/DiamondRounds.v` states
the six of them and proves them all for the other step's task outside
the round, but a tell of a fact the round holds. `rules/Closing.v` gives `ends_alike` from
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
  rounds alike (`grown_kept` for a task outside). This needs `grown` and
  `decide_grown` for a task moved from one group to another.

## The six cases

- `meet_absorb_kept`: a drop of the attempt around the round; proved for
  a task outside the round (`ended_absorbs_kept`), left inside
  (`meet_absorb_kept_inside`).
- `meet_simple_kept`: a simple step; proved outside the round
  (`simple_kept_alike`) but for a tell of a fact the round holds
  (`meet_simple_kept_tell`: they meet at the keep, and a refusal in one
  order is a refusal in the other, by the consistency of the machine the
  other order reaches); left inside (`meet_simple_kept_inside`).
- `meet_drop_kept`: a drop apart from the round, proved
  (`ended_kept_alike`); of an attempt inside it, left
  (`meet_drop_kept_inside`).
- `meet_leave_kept`, proved: a block leaves; its frame is apart from the
  round's, so the two joins never meet.
- `meet_kept_kept`: another round kept, apart or one inside the other.
- `meet_kept_plan`: a group's step, apart from the round or inside it.
