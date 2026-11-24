# Fixing: `fault_now` reads an equation task inside a failed group

Track: order (`explore/necessary-order`).

`TwoHeads` waits while an equation of the class runs (`settling`), and
reads every task, those of a failed group too, which never run again and
which `alike` does not compare. TH4 (`PAIRS=1 sh search/holes.sh TH4`):
two alike reached states, one faulting and one not.
