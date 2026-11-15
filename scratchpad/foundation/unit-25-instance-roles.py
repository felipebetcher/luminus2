"""Unit 25: the instances of the library are found by the table of
instances, not by a role. Removes `role(x_of_y)` from each `#[role(x_of_y),
instance]` of the library and of `tests/std`. Run from the root; safe to run
twice."""
import glob
import re

ROLE = re.compile(
    r"#\[role\((?:order|addition|subtraction|multiplication|division|remainder|"
    r"decidable_order|decidable_equality)_of_[a-z_]+\), instance\]"
)
for path in sorted(glob.glob("library/*.lus") + glob.glob("tests/std/*.lus")):
    with open(path) as file:
        text = file.read()
    changed = ROLE.sub("#[instance]", text)
    if changed != text:
        with open(path, "w") as file:
            file.write(changed)
        print(path)
