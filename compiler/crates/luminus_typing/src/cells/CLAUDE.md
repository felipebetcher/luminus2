# Cells

The rules of memory cells (`language/memory.md`): the frame of a cell
type, the cell of each field and its address, what an access is made
of, the cut and the mend, lists and arrays, views, the cut by field
through an instance, and the tag of a value in a cell.

- What an access, a shell and a content are made of is read in
  `access.rs` alone, by the place the role of each former gives its
  arguments; a rule that reads an argument by its place itself reads it
  again where a role changes.
- Each rule here is a rule of parts (`kernel/steps/parts.rs`): what it
  asks is one step, and its state says which part it asks. A rule that
  walks a part itself takes the walk from its driver.
