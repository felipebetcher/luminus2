"""Unit 29: the role of the number of a literal word or float is `Known::NumberOf`.

`Known::View { view: View::NaturalOf { fixed } | IntegerOf { fixed } | BitsOf, of }`
becomes `Known::NumberOf { number: NumberOf::Natural { fixed } | Integer { fixed } | Bits, of }`,
and `Computed::View` is `Computed::NumberOf`, so that `Known::View` names the trait
`View` of a view into a number system. Run from the root; safe to run twice.
"""

import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parents[2] / "compiler" / "crates"

REPLACEMENTS = [
    (r"\bKnown::View \{", "Known::NumberOf {"),
    (r"\bView::NaturalOf\b", "NumberOf::Natural"),
    (r"\bView::IntegerOf\b", "NumberOf::Integer"),
    (r"\bView::BitsOf\b", "NumberOf::Bits"),
    (r"\bComputed::View\(", "Computed::NumberOf("),
    (r"\bview: NumberOf::", "number: NumberOf::"),
]

for path in ROOT.rglob("*.rs"):
    text = path.read_text()
    new = text
    for pattern, replacement in REPLACEMENTS:
        new = re.sub(pattern, replacement, new)
    if new != text:
        path.write_text(new)
        print(path.relative_to(ROOT))
