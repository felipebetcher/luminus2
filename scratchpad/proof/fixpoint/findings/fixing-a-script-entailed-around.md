# Fixing: a group's script counts what the store around entails

- Track: explanation (`explore/necessary-explanation`).
- Covers the search's SC1 and EX7. `script_of` reads every equation of a
  group's own layer that names a hole made outside it with no value
  around as pending, even where the store around holds that equation
  already.
  - SC1, running: a frame tells `?a = ?b` before an action of its block
    does. The frame then never settles, is refused as stuck, and the
    block answers 2. In the other order it answers 1.
  - EX7, explaining: the explanation keeps a tell the view holds already
    in the layer, for where it came from. The frame's script then
    pends, the frame is refused as stuck, and a block that answers in
    the run meets `GivenUp`. This breaks `explains_only_refusals`.
