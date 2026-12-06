# Types

What conversion asks of a type: its telescope, its constructors, the
walk of a type and the properties read through it (what can be built,
the class, the kind, the judgments), the names the rules know, and the
type of a call or of a value that waits.

- A property of a type is a `Property` of the one walk (`walk.rs`),
  never a walk of its own: two walks part on a shape one of them
  forgets. Whether a type has one value is the walk of `OneValue`
  alone, which conversion, the cut and the mend all ask.
- Whoever reads the variables a walk made (`walking.made`) takes them
  back when it is done: what is left there is read by the next walk.
