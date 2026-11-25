# Claimed: a wait reads one hole

Session: the wait answered through any of its holes at settling
(`feat/wait-any-hole`).

The cause: a reading that answers through any of several holes, as the
unifier's of `?f(?g[x]) = x` does, waits on one hole at a time, so where
only a later hole is told it stays stuck in every order
(`the_first_alone_misses`, `Necessity.v`). It shows as
`what_is_no_pattern_waits_until_its_hole_is_told` and
`what_is_no_pattern_is_read_again_once_its_flexible_hole_is_told`
(`luminus_elaboration/src/tests.rs`).

The fix: `HeadOf` lists holes; while the group can move it answers by its
first, and when the group settles with the first open the engine answers
every such wait through each of its holes that has a head, before the
group's own step and any choice. In `Engine.v`, `luminus_rules`,
`luminus_machine` and `read_told`, after the heads session's change of
`HeadOf` lands.
