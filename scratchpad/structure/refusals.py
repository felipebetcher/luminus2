# Run from the repository root: python3 -I scratchpad/structure/refusals.py [--dump FAMILY]
"""Group the refusals at run time of compiler/crates/*/src by what each checks.

Comments, strings and `#[cfg(test)]` modules are blanked first. Each call of
`malformed(` is classed by the statement around it: the text from the end of
the statement before it (a `;`, or a `{`/`}` that opens or closes a block,
whichever is last) to the call, plus the call's own line. The first family
whose pattern matches that text wins, in the order of FAMILIES. Where only
"present" or nothing matches, the 600 bytes before the call within its
function are read the same way, "present" left out. A scan sees
text, not types: it groups, and reading decides.
"""

import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path("compiler/crates")


def blank(source):
    """The source with comments, strings and chars as spaces; lines kept."""
    out = []
    index, length = 0, len(source)
    while index < length:
        char = source[index]
        two = source[index : index + 2]
        if two == "//":
            end = source.find("\n", index)
            end = length if end < 0 else end
            out.append(" " * (end - index))
            index = end
        elif two == "/*":
            depth, end = 1, index + 2
            while end < length and depth:
                if source.startswith("/*", end):
                    depth, end = depth + 1, end + 2
                elif source.startswith("*/", end):
                    depth, end = depth - 1, end + 2
                else:
                    end += 1
            out.append(re.sub(r"[^\n]", " ", source[index:end]))
            index = end
        elif char == "r" and re.match(r'r#*"', source[index:]) and not (
            index and (source[index - 1].isalnum() or source[index - 1] == "_")
        ):
            hashes = re.match(r"r(#*)\"", source[index:]).group(1)
            close = '"' + hashes
            end = source.find(close, index + 2 + len(hashes))
            end = length if end < 0 else end + len(close)
            out.append(re.sub(r"[^\n]", " ", source[index:end]))
            index = end
        elif char == '"':
            end = index + 1
            while end < length and source[end] != '"':
                end += 2 if source[end] == "\\" else 1
            end += 1
            out.append(re.sub(r"[^\n]", " ", source[index:end]))
            index = end
        elif char == "'" and re.match(r"'(\\.|[^\\'])'", source[index:]):
            match = re.match(r"'(\\.[^']*|[^\\'])'", source[index:])
            out.append(" " * len(match.group(0)))
            index += len(match.group(0))
        else:
            out.append(char)
            index += 1
    text = "".join(out)
    # Blank `#[cfg(test)]` items: from the attribute to the brace that closes.
    for match in reversed(list(re.finditer(r"#\[cfg\(test\)\]", text))):
        start = match.start()
        brace = text.find("{", match.end())
        semicolon = text.find(";", match.end())
        if brace < 0 or (0 <= semicolon < brace):
            continue
        depth, end = 0, brace
        while end < len(text):
            if text[end] == "{":
                depth += 1
            elif text[end] == "}":
                depth -= 1
                if depth == 0:
                    break
            end += 1
        text = text[:start] + re.sub(r"[^\n]", " ", text[start : end + 1]) + text[end + 1 :]
    return text


# Ordered: the first that matches the statement wins.
FAMILIES = [
    # A wait read where the reader says nothing waits.
    ("wait", r"Stuck|where_nothing_waits|Shape::Unknown|Value::Unknown|Value::Suspended|Blocking::"),
    # A member of the library found by its role.
    ("role", r"Role::|library_value|memory_value|role_value|\brole\b"),
    # A value at a position of a run of the region.
    ("argument", r"\.argument\(|argument_at\(|\.arguments\(|frame_value\(|\bargument\b|weak_argument|\.given\(\)|\.fields\(\)|split_first|\barguments\[|\bfields\["),
    # One variant of the compiler's own enum: a step, an answer, an end.
    ("variant", r"\b(Step|MatchEnds|Computed|Front|Item|Given|EndValue|End|Choice|Answer|Escape|Ends|Asks|Way|At|Kept|Offer|Tried|Quietly|Rest|BinderForm|CutPart|MendPart|Stands|Walked|Reading|Read)\w*::\w+"),
    # A term of the block read for the form its writer gave it.
    ("form", r"\.form\(|\.sequence\(\)|\.function_type\(\)|\.tuple_type\(\)|\.list\(\)|\.case\(\)|\.elimination\(\)|\.eliminated\(\)|\.over\(\)|\.of\(\)|next_statement|Form::|Term::"),
    # A value read for its head.
    ("head", r"as_it_stands|weak_head|[Ss]ettled|\.shape\(|Value::|Shape::|\.neutral\(\)|\.local\(\)|member_applied|constructor_applied|\.pointed\(|field_signs|family_parts|\.literal\(|Head::|\.rigid\(\)|\.closure\("),
    # A declaration of the kind a mention was made for.
    ("member", r"declaration|former_of|former_mention|constructor|\.mention\(|member|\.declared|signature|known_name|\.known\("),
    # An open entry, an unknown, a local of a table of the check.
    ("entry", r"entry_|unknown|local_of|local_type|\.binding\("),
    # A field an earlier call fills: the second call of an order.
    ("stage", r"telescope|\bframe\b|\.take\(\)|decided|\broot\b|\.as_ref\(\)|\.as_mut\(\)|is_some\(\)|is_none\(\)|\bself\.\w+\s*else|innermost|\.current"),
    # Two counts agree.
    ("count", r"\.count\(\)\s*!=|\.len\(\)\s*!=|!=\s*[\w.]+\.count\(\)|!=\s*[\w.]+\.len\(\)|\.count\(\)\s*[<>]|\.len\(\)\s*[<>]|>=\s*[\w.]+\.(count|len)\(\)"),
    # An arithmetic that fits its word.
    ("arithmetic", r"checked_|try_from|try_into|u32::MAX|usize::MAX|difference\("),
    # A position inside a table.
    ("index", r"\.get\(|\.get_mut\(|\.item\(|\.nth\(|\.first\(\)|\.last\(\)|\.last_mut\(\)|\.pop\(\)|\[[^\]]*\]|\.split_at|\.find\(|find_map|position\("),
    # Any other value that may be absent.
    ("present", r"\.ok_or|let\s+Some\(|\?\s*else|else\s*\{|None\s*=>"),
]


def statement_before(text, position):
    """The text of the statement a call at `position` stands in."""
    start = max(text.rfind(";", 0, position), text.rfind("{", 0, position), text.rfind("}", 0, position))
    line_end = text.find("\n", position)
    window = text[start + 1 : line_end if line_end >= 0 else len(text)]
    # A `let … else {` puts the statement before its `{`: take it too.
    if re.match(r"\s*return\b|\s*Err\(", window) or re.search(r"else\s*$", text[:start + 1].rstrip("{").rstrip()):
        before = max(text.rfind(";", 0, start), text.rfind("{", 0, start), text.rfind("}", 0, start))
        window = text[before + 1 : start + 1] + window
    return window


def scan():
    calls = []
    for path in sorted(ROOT.glob("*/src/**/*.rs")):
        crate = path.parts[2]
        text = blank(path.read_text())
        for match in re.finditer(r"\bmalformed\(", text):
            if re.search(r"fn\s+$", text[max(0, match.start() - 4) : match.start()]):
                continue
            window = statement_before(text, match.start())
            family = next((name for name, pattern in FAMILIES if re.search(pattern, window)), "other")
            if family in ("present", "other"):
                # What made the value may be a statement or two before.
                wider = text[max(0, match.start() - 600) : match.start()]
                wider = wider[max(0, wider.rfind("fn ")) :]
                family = next(
                    (name for name, pattern in FAMILIES[:-1] if re.search(pattern, wider)),
                    family,
                )
            line = text.count("\n", 0, match.start()) + 1
            calls.append((family, crate, f"{path}:{line}", " ".join(window.split())))
    return calls


def others():
    counts = defaultdict(Counter)
    patterns = {
        "expect": r"\.expect\(",
        "unwrap": r"\.unwrap\(\)",
        "assert": r"\bassert(_eq|_ne)?!",
        "debug_assert": r"\bdebug_assert(_eq|_ne)?!",
        "unreachable": r"\bunreachable!",
        "panic": r"\bpanic!",
        "index_brackets": r"\w\[[^\]\[]+\]",
        "Misplaced": r"Wrong::Misplaced\b",
        "PartDropped": r"Wrong::PartDropped\b",
        "LeftOpen": r"Wrong::LeftOpen\b",
        "Unread": r"Wrong::Unread\b",
        "ConstantNotClosed": r"Wrong::ConstantNotClosed\b",
        "Given": r"Wrong::Given\(",
        "NotRefuted": r"Wrong::NotRefuted\b",
        "Unfitted": r"Wrong::Unfitted\b",
        "outlived": r"\boutlived\(",
        "Identity": r"\bIdentity\b",
    }
    for path in sorted(ROOT.glob("*/src/**/*.rs")):
        crate = path.parts[2]
        text = blank(path.read_text())
        for name, pattern in patterns.items():
            found = len(re.findall(pattern, text))
            if found:
                counts[name][crate] += found
    return counts


def main():
    calls = scan()
    if len(sys.argv) > 2 and sys.argv[1] == "--dump":
        for family, crate, place, window in calls:
            if family == sys.argv[2]:
                print(place, "|", window[-240:])
        return
    by_family = defaultdict(Counter)
    for family, crate, _, _ in calls:
        by_family[family][crate] += 1
    print(f"malformed( calls: {len(calls)}")
    for family, _ in FAMILIES + [("other", None)]:
        crates = by_family[family]
        print(f"  {family:12} {sum(crates.values()):4}  " + ", ".join(f"{c.removeprefix('luminus_')} {n}" for c, n in crates.most_common()))
    print("other refusals and panics:")
    for name, crates in others().items():
        print(f"  {name:18} {sum(crates.values()):4}  " + ", ".join(f"{c.removeprefix('luminus_')} {n}" for c, n in crates.most_common()))


main()
