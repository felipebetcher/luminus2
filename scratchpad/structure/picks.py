"""The `match`es that list every variant of an enum and pick one.

    python3 scratchpad/structure/picks.py [--list] [crate ...]

A pick: every arm but those of one variant gives one answer, the same
text, and binds nothing (`None`, `false`, `Ok(None)`, `{}`, ...). Its list
guards nothing: a variant added is one more name in the "no" arm. A
decision: any other `match` whose arms name variants of one enum, a list
of three or more of them in one arm among them. A list of variants in a
pick that holds a comment is reported apart (`commented`): the comment
may say why a form answers "no", and the reader decides.

Read from the text of `compiler/crates/*/src`, comments blanked; exact
for `match`es whose arms are paths `Enum::Variant` or `Self::Variant`.
"""

import collections
import os
import re
import sys

ROOT = os.path.join(os.path.dirname(__file__), "..", "..", "compiler", "crates")
# The enums of forms: those the tidy asks whole (`asked_whole`, with the
# aliases of `ValueForm`) and those whose readers it sends to a question
# (`luminus_tidy`, `variants.rs`, `VARIANTS`).
FORMS = {
    "ValueForm", "AsItStands", "SettledHead", "Form", "Declaration", "SequenceStatement",
    "EliminationShape", "LiteralNode", "RowNode", "Elimination", "Head", "Shape", "HeadShape",
    "LiteralShape", "Expression", "Postfix", "Pattern", "StatementForm", "BinderForm",
    "LiteralKind", "Step", "Naming", "OfPlace", "TypeSource", "OperationForm",
    "FunctionWritten", "PartWithEnds", "Declaring",
}
PATH = re.compile(r"((?:[A-Z]\w*|Self)(?:<[^>]*>)?)::([A-Z]\w*)")


def blank_comments(text):
    """Comments and string literals blanked, lengths kept."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith("//", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text.startswith("/*", i):
            j = text.find("*/", i + 2)
            j = n if j < 0 else j + 2
            out.append(re.sub(r"[^\n]", " ", text[i:j]))
            i = j
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('"' + " " * (j - i - 1) + '"')
            i = j + 1
        elif text[i] == "'" and i + 2 < n and (text[i + 2] == "'" or text[i + 1] == "\\"):
            j = text.find("'", i + 2 if text[i + 1] == "\\" else i + 1)
            out.append(" " * (j - i + 1))
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def closing(code, at):
    """The index of the bracket that closes the one at `at`."""
    depth = 0
    for i in range(at, len(code)):
        c = code[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
            if depth == 0:
                return i
    return len(code)


def top_level(text, separator):
    parts, depth, start, i = [], 0, 0, 0
    while i < len(text):
        c = text[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and text.startswith(separator, i):
            parts.append(text[start:i])
            start = i + len(separator)
            i += len(separator)
            continue
        i += 1
    parts.append(text[start:])
    return parts


def arms(code, start, end):
    """The arms of a match body code[start:end]: (pattern, body, at)."""
    found, i = [], start
    while i < end:
        while i < end and code[i] in " \n\t,":
            i += 1
        if i >= end:
            break
        depth, j = 0, i
        while j < end:
            c = code[j]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
            elif depth == 0 and code.startswith("=>", j):
                break
            j += 1
        pattern = code[i:j]
        k = j + 2
        while k < end and code[k] in " \n\t":
            k += 1
        if k < end and code[k] == "{":
            body_end = closing(code, k) + 1
        else:
            depth, body_end = 0, k
            while body_end < end:
                c = code[body_end]
                if c in "([{":
                    depth += 1
                elif c in ")]}":
                    depth -= 1
                elif depth == 0 and c == ",":
                    break
                body_end += 1
        found.append((pattern.strip(), code[k:body_end].strip(), i))
        i = body_end + 1
    return found


def guarded(pattern):
    return pattern.split(" if ", 1)[0] if " if " in pattern else pattern


def alternatives(pattern):
    pattern = guarded(pattern).strip()
    if pattern.startswith("(") and pattern.endswith(")") and closing(pattern, 0) == len(pattern) - 1:
        pattern = pattern[1:-1]
    return [a.strip() for a in top_level(pattern, "|") if a.strip()]


def binds(alternative):
    """Whether a pattern binds a name: a lowercase word that is no path."""
    inner = re.sub(r"(?:[A-Z]\w*|Self)(?:<[^>]*>)?::[A-Z]\w*", "", alternative)
    inner = re.sub(r"\b(?:Some|None|Ok|Err|true|false|ref|mut)\b", "", inner)
    return re.search(r"\b[a-z]\w*\b", inner.replace("_", "")) is not None and "@" not in alternative \
        or "@" in alternative


def variant_of(alternative):
    m = re.match(r"^(?:\w+\s*@\s*)?\(?\s*" + PATH.pattern, alternative)
    return (m.group(1), m.group(2)) if m else None


def impl_of(code, at):
    """The type of the `impl` block a position stands in, for `Self`."""
    found = None
    for m in re.finditer(r"^impl\b[^{]*?\b(?:for\s+)?(\w+)(?:<[^{]*>)?\s*(?:where[^{]*)?\{", code[:at], re.M):
        if closing(code, m.end() - 1) > at:
            found = m.group(1)
    return found


def matches(path):
    text = open(path, encoding="utf-8").read()
    code = blank_comments(text)
    for m in re.finditer(r"\bmatch\b", code):
        open_at, depth = None, 0
        for i in range(m.end(), len(code)):
            c = code[i]
            if c in "([":
                depth += 1
            elif c in ")]":
                depth -= 1
            elif c == "{" and depth == 0:
                open_at = i
                break
            elif c == ";" and depth == 0:
                break
        if open_at is None:
            continue
        close_at = closing(code, open_at)
        found = arms(code, open_at + 1, close_at)
        yield m.start(), close_at, found, text, impl_of(code, m.start())


def judge(found, text, at, end):
    """('pick' | 'decision' | None, the enum, list lines)."""
    by_variant, enums = [], set()
    for pattern, body, _ in found:
        alts = alternatives(pattern)
        vs = [variant_of(a) for a in alts]
        if not alts or any(v is None for v in vs):
            return None, None, 0
        for v in vs:
            enums.add(v[0])
        by_variant.append((pattern, body, alts, [v[1] for v in vs]))
    if len(enums) != 1 or len(by_variant) < 2:
        return None, None, 0
    widest = max(len(v[3]) for v in by_variant)
    if widest < 3:
        return None, None, 0
    enum = enums.pop()
    lines = text[at:end].count("\n") + 1
    # Group the arms by answer; a pick has one answer for all arms but those
    # of one variant, and those arms bind nothing.
    answers = collections.defaultdict(list)
    for pattern, body, alts, names in by_variant:
        answers[body.rstrip(",").strip()].append((pattern, alts, names))
    for answer, group in answers.items():
        if any(binds(a) for _, alts, _ in group for a in alts) or any(" if " in p for p, _, _ in group):
            continue
        others = [(p, alts, names) for body, g in answers.items() if body != answer for (p, alts, names) in g]
        picked = {n for _, _, names in others for n in names}
        if len(picked) == 1:
            return "pick", enum, lines
    return "decision", enum, lines


def main():
    listing = "--list" in sys.argv
    crates = [a for a in sys.argv[1:] if not a.startswith("--")]
    picks, decisions = collections.Counter(), collections.Counter()
    pick_lines, by_enum = 0, collections.Counter()
    for crate in sorted(os.listdir(ROOT)):
        if crates and crate not in crates:
            continue
        for directory, _, files in os.walk(os.path.join(ROOT, crate, "src")):
            for name in sorted(files):
                if not name.endswith(".rs"):
                    continue
                path = os.path.join(directory, name)
                for at, end, found, text, impl in matches(path):
                    kind, enum, lines = judge(found, text, at, end)
                    if enum == "Self":
                        enum = impl
                    if enum not in FORMS and "--all" not in sys.argv:
                        continue
                    if kind == "pick":
                        picks[crate] += 1
                        pick_lines += lines
                        by_enum[enum] += 1
                        if listing:
                            line = text[:at].count("\n") + 1
                            print(f"pick\t{enum}\t{os.path.relpath(path, ROOT)}:{line}")
                    elif kind == "decision":
                        decisions[crate] += 1
    print("picks by crate:", dict(picks), "total", sum(picks.values()), "lines", pick_lines)
    print("picks by enum:", dict(by_enum))
    print("decisions (full lists that stay):", sum(decisions.values()), dict(decisions))


if __name__ == "__main__":
    main()
