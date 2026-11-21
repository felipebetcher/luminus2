# Each coroutine made and run in a frame of its own (`begin_made`), so
# the plain part of a call keeps no coroutine's state on the native
# stack: apply after `forms_copy.py`.

import re

for name in NEW:
    NEW[name] = NEW[name].replace("pausable::begin_copy(", "pausable::begin_made(")
    NEW[name] = re.sub(
        r"#\[coroutine\]\n(\s*)move \|mut resume: Resume\|",
        r"move || {\n\1#[coroutine]\n\1move |mut resume: Resume|",
        NEW[name],
    )

for name in NEW:
    lines = NEW[name].split("\n")
    out, opened = [], []
    for i, line in enumerate(lines):
        out.append(line)
        if line.rstrip().endswith("move || {"):
            opened.append(len(line) - len(line.lstrip()))
        # The coroutine's closing `},` at the indent it opened at.
        if opened and line.strip() == "}," and len(line) - len(line.lstrip()) == opened[-1]:
            out[-1] = line[: len(line) - 1]
            out.append(" " * opened[-1] + "},")
            opened.pop()
    assert not opened, name
    NEW[name] = "\n".join(out)

FORMS = {}
