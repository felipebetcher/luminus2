# frame_untouched: an open trial's frame is written from around it

- Statement: `frame_untouched` (`necessary/Trials.v`).
- It changes the engine.
- Counterexample: the program FU2 of `search/holes.sh`. In block 0's
  try, a frame F posts action 60 and opens a frame c. Frame c tells
  `?a = List(?x)` and posts choice 50, whose trial n waits on `?h`, a hole
  made in the try.
  - n waits on a hole made outside its frame, so it is not stable. The
    try is stable, and its barrier freezes fact 8 while n is open.
  - That answers 60's read in F, which tells `?a = List(Nat)` there. The
    meeting reaches c, whose own layer holds more of `?a`'s class. It
    tells `?x = Nat` in c and posts the pair there. Frame c moves while n
    is open, and the search prints `BROKEN frame_untouched`.
  - Where the values are ones no head takes apart, the meeting would
    start an equation task in c, which runs beside the trial.
  - The same step breaks `alike_steps_alike`. Whether n's own layer also
    takes `?x = Nat` follows the order in which the meeting visits the
    groups inside F.
- Cause: new. A barrier around an open trial still decides, because the
  trial's stability is read against its frame, not against that barrier.
  What the barrier wakes then writes into the frame through a meeting.
- Fixes to weigh:
  - Read a trial's stability against the innermost barrier around it, the
    one that opens its choices. Then that barrier never settles while the
    trial is open, and nothing around the frame steps.
  - Or let a frame take in what is told around it, and narrow
    `frame_untouched` to the trial's own steps. That still lets an
    equation task run in the frame beside the trial, and it leaves the
    `alike_steps_alike` break of FU2.
- FU1, where a barrier further out opens a trial around the whole frame,
  changes the frame's `up` alone. That trial sets the frame aside whole,
  so the statement now reads a frame group by what it holds (`contents`).
