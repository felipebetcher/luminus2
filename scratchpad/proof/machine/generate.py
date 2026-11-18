"""Writes Cases.v: every run a theorem of the catalogue states, as a case of
Library.v, run on Design.v and on the machine.

A theorem's statement is read as `let`s and conjuncts. A conjunct that is
a block's run (`Runs`, `Cycles`, `Searches`, `Tentative`, `block_runs`,
`Kept`, `Settled`, `Reports`) becomes a case; any other (a raw `go`, a
lemma for every value, a run under another conductor) is listed in a
comment as not run. Usage: python3 generate.py CATALOGUE_DIR > Cases.v
"""
import re
import sys

FILES = ["Context", "Remembering", "Improving", "TakingBack", "Refinement", "Waking", "Choosing",
         "Walks", "Evidence", "Limits", "Reporting", "Computing", "Orders"]


def split_top(text, sep):
    """Splits at `sep` where no parenthesis is open."""
    parts, depth, start, i = [], 0, 0, 0
    while i < len(text):
        c = text[i]
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        elif depth == 0 and text.startswith(sep, i):
            parts.append(text[start:i])
            i += len(sep)
            start = i
            continue
        i += 1
    parts.append(text[start:])
    return [p.strip() for p in parts]


def args_of(text):
    """The arguments of an application, each a word or a parenthesized group."""
    out, depth, cur = [], 0, ""
    for c in text:
        if c in " \n" and depth == 0:
            if cur:
                out.append(cur)
            cur = ""
            continue
        if c == "(":
            depth += 1
        elif c == ")":
            depth -= 1
        cur += c
    if cur:
        out.append(cur)
    return out


def strip(text):
    text = text.strip()
    while text.startswith("(") and text.endswith(")"):
        depth = 0
        for i, c in enumerate(text):
            depth += c == "("
            depth -= c == ")"
            if depth == 0 and i < len(text) - 1:
                break
        else:
            text = text[1:-1].strip()
            continue
        break
    m = re.match(r"exists [\w ]+,\s*(.*)$", text, re.S)
    return strip(m.group(1)) if m else text


def lets(stmt):
    """The `let x := e in` in front of a statement, and the rest."""
    bound = []
    while stmt.lstrip().startswith("let "):
        stmt = stmt.lstrip()[4:]
        depth, i = 0, 0
        while True:
            c = stmt[i]
            depth += c == "("
            depth -= c == ")"
            if depth == 0 and re.match(r"\sin\s", stmt[i:i + 4]):
                break
            i += 1
        bound.append(stmt[:i].strip())
        stmt = stmt[i + 4:]
    return bound, stmt


def case(file, head, a):
    """The arguments of `case` for one run, or None."""
    std = "(improve_by laws) (final_by laws) no_cells"
    if head in ("Runs", "Improving.Runs"):
        q = "Improving." if head.startswith("Improving") else ""
        rule, s, p = a[0], a[1], a[2]
        return f"(improve_by {q}laws) (final_by {q}laws) no_cells plain {rule} {p} {s}"
    if head == "Cycles":
        return f"{std} building_declared {a[0]} {a[2]} {a[1]}"
    if head == "Searches":
        return f"{std} (staged_by search_stage) searching {a[1]} {a[0]}"
    if head == "Tentative":
        return (f"improve_46 (fun _ _ => true) no_cells (staged_by tentative_stage) tentative "
                f"(tell b_minus_a {a[1]} (keep_check tentative_item (give 0))) {a[0]}")
    if head == "block_runs":
        laws, declare, cells, rule, work, s = a[:6]
        return f"(improve_by {laws}) (final_by {laws}) {cells} {declare} {rule} {work} {s}"
    if head == "Kept":
        return f"{std} plain {a[0]} {a[1]} empty"
    if head == "Settled":
        return f"{std} plain {a[0]} {a[1]} empty"
    if head == "Reports":
        return f"{std} plain (fun _ => refuse) {a[0]} empty"
    return None


def main():
    root = sys.argv[1]
    print("(* Written by generate.py from the catalogue's theorems: each run a")
    print("   theorem states, run on Design.v and on the machine. *)")
    print("From Stdlib Require Import List Arith String.")
    print("From Proof Require Import Design DBounds Machine.")
    print("From Catalogue Require Import Library " + " ".join(FILES) + ".")
    print("From OnMachine Require Import Library.")
    print("Import ListNotations.")
    print("Open Scope string_scope.\n")
    for file in FILES:
        text = open(f"{root}/{file}.v").read()
        print(f"Module On_{file}.\nImport {file}.\nDefinition cases := [")
        rows, skipped = [], []
        for m in re.finditer(r"^Theorem (\w+)([^:\n]*):(.*?)\nProof\.", text, re.S | re.M):
            name, params, stmt = m.group(1), m.group(2).strip(), m.group(3)
            if params:
                skipped.append(f"{name} (for every {params})")
                continue
            bound, body = lets(stmt)
            prefix = "".join(f"let {b} in " for b in bound)
            for i, conj in enumerate(split_top(body.rstrip().rstrip("."), "/\\")):
                conj = strip(conj)
                words = args_of(conj)
                if not words:
                    continue
                got = case(file, words[0], words[1:])
                label = f"{name} {i + 1}"
                if got is None:
                    skipped.append(f"{label}: {words[0]}")
                else:
                    rows.append(f'  ({prefix}case "{file} {label}" {got})')
        print(";\n".join(rows))
        print("].")
        if skipped:
            print("(* Not run: " + "; ".join(skipped) + ". *)")
        print(f"End On_{file}.\n")
    print("""(* The two cases whose conductor asks two blocks, in both orders. *)
Module On_two_blocks.
Import Waking.
Definition settles_its_own pick := blocks_on_machine pick (improve_by laws) (final_by laws) no_cells plain
  (in_block teller two_blocks) [block; reader].
Definition settles_its_own' pick := blocks_on_machine pick (improve_by laws) (final_by laws) no_cells plain
  (in_block teller two_blocks) [reader; block].
End On_two_blocks.
Module On_one_teller.
Import Orders.
Definition one_teller pick := blocks_on_machine pick (improve_by laws) (final_by laws) no_cells plain
  (in_block (tell 0 1 (give 0)) other_block) [block; 1].
Definition one_teller' pick := blocks_on_machine pick (improve_by laws) (final_by laws) no_cells plain
  (in_block (tell 0 1 (give 0)) other_block) [1; block].
End On_one_teller.
""")
    for file in FILES:
        print(f"Eval vm_compute in On_{file}.cases.")
    for f in ["On_two_blocks.settles_its_own", "On_two_blocks.settles_its_own'", "On_one_teller.one_teller", "On_one_teller.one_teller'"]:
        for pick in ["first", "last"]:
            print(f"Eval vm_compute in {f} {pick}.")


main()
