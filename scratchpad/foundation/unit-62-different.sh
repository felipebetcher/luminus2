#!/bin/sh
# Unit 62: `Conversion::Different` holds a `No`, which only the maker
# makes (`Check::different`, `different_since`). Rewrites a comparison
# with it into `.differs()` and a pattern into `Conversion::Different(_)`.
# A construction left `Conversion::Different(_)` in an expression does
# not compile: it calls the maker by hand. Run from the root of the
# repository; safe to run twice.
set -e
cd "$(dirname "$0")/../.."
python3 - <<'EOF'
import pathlib, re
for path in pathlib.Path("compiler/crates").rglob("*.rs"):
    text = path.read_text()
    new = re.sub(r"(\w+) == Conversion::Different\b(?!\()", r"\1.differs()", text)
    new = re.sub(r"(\w+) != Conversion::Different\b(?!\()", r"!\1.differs()", new)
    new = re.sub(r"Conversion::Different\b(?!\()", "Conversion::Different(_)", new)
    if new != text:
        path.write_text(new)
        print(path)
EOF
