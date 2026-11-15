#!/usr/bin/env python3
"""The mechanical part of unit 17's step 2, the roles: run it from the root
of the repository on a branch cut before that step, then rebase over it.
It rewrites the uses in the elaborator, not the modules unit 17 rewrote by
hand (`roles.rs`, `names.rs`, the table of `definition.rs`). It is safe to
run twice: each substitution finds nothing the second time.

- `unknowns::Role` (what fills an unknown) becomes `Purpose`;
- `library::Name` becomes `roles::Role`, `spelling` `name`, `of_spelling`
  `of_name`;
- the lookups by spelling become `Elaboration::role(role)`, with no
  `before`, no `home` and no module; `known_name`, `knows` and
  `equal_in_file` become `role_mention`, `role_in_scope` and
  `equal_of_role`; `pointer_home(..)?.is_none()` becomes
  `!is_pointer(..)?`; `cells::library_in(.., home)` becomes
  `cells::role(..)`; the domains of parts, rationals and floats carry
  nothing.

How to rebase a branch over unit 17 with it, from five landings:
- Take `main`'s side of each conflicted file, run this script, then write
  the hand edits again. Writing them before a second run lets the script
  rename them too.
- Which `Role` a file means is decided by its `use` line. A file that
  imports `crate::unknowns::Role` cannot also import the library's `Role`
  bare, so every bare `Role` in it is the unknowns' (`Purpose`). A whole
  path such as `crate::unknowns::Role::Hole` is rewritten in place and
  says nothing about the rest of the file. Code from a branch that already
  renamed gets only the variants no library role shares; `Part` is in
  both.
- Code whose shape the script does not foresee stays by hand, as
  `Choice<'a>` in `unify.rs` did.

It ends with `cargo fmt`. What it leaves to the compiler: a `let now` or a
`let home` it made unused.
"""
import glob
import re
import subprocess

SOURCE = 'compiler/crates/luminus_elaborator/src/'
UNKNOWN = r'Late|Hole|Binder|Token|Made|Part|Kind'

for path in sorted(glob.glob(SOURCE + '*.rs')):
    text = original = open(path).read()
    name = path[len(SOURCE):]
    # The unknowns' `Role`: by its whole path, and in a file that imports
    # it, or in its own, where it cannot also import the library's `Role`
    # bare, so every `Role` in it is the unknowns'.
    text = text.replace('crate::unknowns::Role::', 'crate::unknowns::Purpose::')
    unknowns = ((name == 'unknowns.rs' and 'pub(crate) enum Role' in text)
                or re.search(r'use crate::unknowns::Role;', text)
                or re.search(r'use crate::unknowns::\{[^}]*\bRole\b', text))
    if unknowns:
        text = text.replace('crate::unknowns::Role', 'crate::unknowns::Purpose')
        text = re.sub(r'(unknowns::\{[^}]*)\bRole\b', r'\1Purpose', text)
        text = re.sub(r'(?<![:\w.])Role::(' + UNKNOWN + r')\b', r'Purpose::\1', text)
        text = re.sub(r'(?<![:\w.])Role\b(?!::)', 'Purpose', text)
    elif re.search(r'use crate::unknowns::(\{[^}]*\bPurpose\b|Purpose;)', text):
        # A file renamed already that brought new uses: where it imports no
        # role, every `Role` is the unknowns'; where it does, the variants
        # only the unknowns' has.
        if 'roles::Role' not in text:
            text = re.sub(r'(?<![:\w.])Role\b', 'Purpose', text)
        else:
            text = re.sub(r'(?<![:\w.])Role::(Late|Hole|Binder|Token|Made|Kind)\b',
                          r'Purpose::\1', text)
    # The library's `Name`.
    if 'crate::library::Name' in text:
        text = text.replace('crate::library::Name', 'crate::roles::Role')
        text = re.sub(r'(?<![:\w])Name::(?=[A-Z])', 'Role::', text)
        text = re.sub(r'(?<![:\w.])Name\b(?!::|\()', 'Role', text)
    text = text.replace('crate::library::Name', 'crate::roles::Role')
    text = text.replace('Name::of_spelling(', 'Role::of_name(')
    text = text.replace('.spelling()', '.name()')
    # The lookups.
    text = re.sub(r'\.library_member\(\s*([^,]+?),\s*(?:None|Some\([a-z_]+\))\s*,?\s*\)',
                  r'.role(\1)', text)
    text = re.sub(r'\.library_member_in\(\s*([^,]+?),\s*(?:[^()]|\([^()]*\))*?,?\s*\)',
                  r'.role(\1)', text)
    text = re.sub(r'\.library_member_of\(\s*(?:crate::names::)?LibraryModule::\w+,\s*([^,]+?),'
                  r'\s*(?:None|Some\([a-z_]+\))\s*,?\s*\)', r'.role(\1)', text)
    text = re.sub(r'\bknown_name\(', 'role_mention(', text)
    text = text.replace(', known_name,', ', role_mention,').replace('known_name, ', 'role_mention, ')
    text = re.sub(r'(?<![\w.])((?:crate::expression::)?)knows\(check,', r'\1role_in_scope(check,', text)
    text = re.sub(r'\bequal_in_file\b', 'equal_of_role', text)
    text = re.sub(r'crate::operators::pointer_home\(check, ([\w.()]+)\)\?\.is_none\(\)',
                  r'!crate::operators::is_pointer(check, \1)?', text)
    text = re.sub(r'\n\s*let home = (?:crate::cells::)?home\(check, \w+\)\?;', '', text)
    text = re.sub(r'(crate::cells::)?library_in\(check, (\w+), ([\w:*]+), home\)',
                  lambda m: (m.group(1) or '') + 'role(check, %s, %s)' % (m.group(2), m.group(3)),
                  text)
    text = re.sub(r'crate::operators::library_in\(check, (\w+), ([\w:*]+), (\w+), \w+\)',
                  r'crate::literals::library(check, \1, \2, \3)', text)
    text = re.sub(r'(?<![\w:])library_in\(check, (\w+), ([\w:*]+), ([\w.()]+), \w+\)',
                  r'library(check, \1, \2, \3)', text)
    text = re.sub(r'(?:crate::operators::)?member_for\(check, (\*?\w+), \w+\)',
                  r'check.run_mut().role(\1)', text)
    text = re.sub(r'Domain::(Part|Rational|Float)\((?:_|None)\)', r'Domain::\1', text)
    text = re.sub(r'Self::(Part|Rational|Float)\(_\)', r'Self::\1', text)
    text = re.sub(r'Domain::of\(check, (\w+), [\w.()]+\)\?', r'Domain::of(\1)', text)
    text = re.sub(r'\.names\.header\.knows\b', '.names.header.library', text)
    # `Logs`, its `Mark` and `Attempt` lost a lifetime they did not use.
    text = re.sub(r'\b(Attempt|Logs|Mark)<\'\w+>', r'\1', text)
    if text != original:
        open(path, 'w').write(text)
        print('rewrote', path)

subprocess.run(['cargo', 'fmt'], cwd='compiler', check=False)
