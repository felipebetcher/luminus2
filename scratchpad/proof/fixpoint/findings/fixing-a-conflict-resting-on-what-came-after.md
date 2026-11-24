# Fixing: a conflict rests on what was told after it

- Track: explanation (`explore/necessary-explanation`).
- Covers `explains_every_refusal` on the search's EX6. Block 0's try
  tells fact 5, which can be told only once, the values 1 and 2: a
  conflict. It then reads fact 8 whole at a barrier, which rests on that
  conflict, and tells fact 5 = 3. The conflict takes that tell in, and
  its sources with it (`absorbed`, `merged_entries`), so it rests on
  itself. The run is refused and the explanation has no root.
- The kind: whether a conflict rests on another is read from sources
  gathered after it was met. Those come from what it takes in later and
  from what is read through the store at the end.
