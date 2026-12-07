//! A question asked of a value, a shape, a form or a declaration is
//! written once, beside its enum, by a `match` that names every variant,
//! and every reader asks it (`compiler/CLAUDE.md`, A defect that recurs).
//! A test for one variant by `matches!`, `if let`, `while let` or
//! `let ... else` says "no" in silence for a variant added later, and for
//! a value not known yet. A test for a variant is refused outside the
//! module that declares its enum, with the question that answers it,
//! unless the module says at its top why it reads the variant itself,
//! `//! tidy(tests_variant <variant>): <why>`: a module of the crate of the
//! enum, or one where the name means another enum.
//!
//! The variants are those of `VARIANTS`, each a part of a pattern that
//! begins a path, as `Expression::` for every variant, and every variant of each enum
//! marked where it is declared, `// tidy(asked_whole): <the question>`,
//! read from the declaration, so a variant added is tested for as the
//! others are; a module reads those by `tests_variant <enum>`. An alias
//! of such an enum, `type SettledHead = ValueForm<..>;`, is read whole under its
//! own name, and a module reads its variants by `tests_variant <alias>`. Of the
//! `Head` of values, `Shape`, `HeadShape` and `LiteralShape` only some
//! variants are listed, and a test for another of their variants passes.
//! The question of a type whose head may be an unknown has three answers
//! (`luminus_rules_conversion`, `weak_head.rs`, `Settled`); the view of a value
//! as it stands has two (`AsItStands`).
//!
//! Time: O(the bytes of the sources times the variants).

use crate::marks::Ledger;
use crate::text::{self, closing, is_word};
use crate::workspace::{File, Workspace};

/// Each variant tested for, as a part of a pattern, and the question that
/// answers it.
#[rustfmt::skip]
const VARIANTS: &[(&str, &str)] = &[
    ("Head::Local(", "Head::local"),
    ("Head::Unknown(", "Head::unknown"),
    ("Head::Definition(", "Head::definition"),
    ("Head::Cast(", "Head::cast"),
    ("Head::Member(", "Head::member"),
    ("Head::Unopened(", "Head::unopened"),
    ("Head::Join(", "Head::join"),
    ("Shape::Local(", "Shape::local"),
    ("Shape::Neutral(", "Shape::neutral"),
    ("Shape::Literal(", "Shape::literal"),
    ("Shape::Tuple(", "Shape::tuple"),
    ("Shape::Unknown {", "Shape::unknown"),
    ("Shape::Rigid(", "Shape::member_applied, or a match that names Constructed"),
    ("Shape::Constructed(", "Shape::member_applied, or a match that names Rigid"),
    ("HeadShape::Local(", "HeadShape::local"),
    ("HeadShape::Definition(", "HeadShape::definition"),
    ("HeadShape::Member(", "HeadShape::member"),
    ("HeadShape::Unknown {", "HeadShape::unknown"),
    ("LiteralShape::List {", "LiteralShape::list"),
    ("Expression::", "Expression::name, named, constructor, operand, literal, tuple, tuple_type, is_hole, is_sort, marked, function, inductive_type, part_with_ends or operation, or Statement::type_source, called_once or path"),
    ("Postfix::", "Postfix::field, call, step or of_place"),
    ("Pattern::", "Pattern::apart, binder_name, bare, discards, on_module or alias, or Statement::pattern_parts"),
    ("StatementForm::", "StatementForm::declaring, binding or expression, or Statement::attributes"),
    ("BinderForm::", "BinderForm::bound, name, default or is_variadic"),
    ("LiteralKind::", "Expression::literal and LiteralKind::takes_the_type_expected, or a match that names every kind"),
    ("Head::Constructor(", "Head::constructor of Pattern::apart"),
    ("Head::Tuple", "Head::is_tuple of Pattern::apart, or Pattern::on_module"),
    ("Step::Field(", "Step::field, or Postfix::field"),
    ("Step::Index(", "Postfix::step, by a match that names every step"),
    ("Step::Dereference", "Postfix::step, by a match that names every step"),
    ("Naming::", "Expression::name, or a match that names every group of Expression::named"),
    ("OfPlace::", "Postfix::step or field, or a match that names every group of Postfix::of_place"),
    ("TypeSource::", "a match that names every group of Statement::type_source"),
    ("OperationForm::", "a match that names every group of Expression::operation"),
    ("FunctionWritten::", "FunctionWritten::body, label or signature, or a match that names every group of Expression::function"),
    ("PartWithEnds::", "a match that names every group of Expression::part_with_ends"),
    ("Declaring::", "a match that names every group of StatementForm::declaring"),
];

/// The argument a module names a variant of `VARIANTS` by: the pattern
/// past its last bracket or path separator, `Head::Local`.
fn argument(pattern: &str) -> &str {
    pattern.trim_end_matches(|c: char| !is_word(c as u8))
}

/// Whether a file declares an enum of the name a pattern begins with.
fn declares(file: &File, pattern: &str) -> bool {
    let name = pattern.split("::").next().unwrap_or(pattern);
    text::starts(&file.code, &format!("enum {name}"))
        .into_iter()
        .any(|at| {
            file.code
                .as_bytes()
                .get(at + 5 + name.len())
                .is_none_or(|byte| !is_word(*byte))
        })
}

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    // The enums asked whole: the file of each, its name, its question and
    // its variants.
    let mut whole: Vec<(String, String, String, Vec<String>)> = Vec::new();
    for (krate, file) in workspace.files() {
        for mark in &file.marks {
            let Some(item) = mark.item.filter(|_| mark.rule == "asked_whole") else {
                continue;
            };
            let line = file.code[item..].lines().next().unwrap_or("");
            let Some(at) = text::starts(line, "enum ").into_iter().next() else {
                continue;
            };
            let name = text::word_at(line, at + 5).to_owned();
            let variants = variants_of(&file.code, item + at, &name);
            if variants.len() < 2 {
                ledger.refuse(
                    "asked_whole",
                    format!(
                        "{}: the variants of `{name}` are not read: {variants:?}",
                        file.name
                    ),
                );
                continue;
            }
            ledger.excused(krate, file, item, "asked_whole", "");
            whole.push((file.name.clone(), name, mark.reason.clone(), variants));
        }
    }
    // An alias of an enum asked whole, `type Alias = Enum<..>;`, is asked
    // whole under its own name: its variants are the enum's, and the
    // file of the alias is a home of them.
    let mut aliases = Vec::new();
    for (_, file) in workspace.files() {
        for at in text::starts(&file.code, "type ") {
            let alias = text::word_at(&file.code, at + 5);
            let rest = file.code[at + 5 + alias.len()..].trim_start();
            let Some(aliased) = rest.strip_prefix('=').map(str::trim_start) else {
                continue;
            };
            let aliased = text::word_at(aliased, 0);
            for (_, name, question, variants) in whole.iter().filter(|entry| entry.1 == aliased) {
                let renamed = variants
                    .iter()
                    .map(|variant| format!("{alias}{}", &variant[name.len()..]))
                    .collect();
                aliases.push((
                    file.name.clone(),
                    alias.to_owned(),
                    question.clone(),
                    renamed,
                ));
            }
        }
    }
    whole.extend(aliases);
    for (krate, file) in workspace.files() {
        for (at, pattern) in tested_patterns(&file.code) {
            let listed = VARIANTS
                .iter()
                .filter(|(variant, _)| !text::starts(pattern, variant).is_empty())
                .map(|&(variant, question)| {
                    (
                        variant,
                        question,
                        argument(variant),
                        declares(file, variant),
                    )
                });
            let read_whole = whole.iter().flat_map(|(home, name, question, variants)| {
                variants
                    .iter()
                    .filter(|variant| names(pattern, variant))
                    .map(move |variant| {
                        (
                            variant.as_str(),
                            question.as_str(),
                            name.as_str(),
                            *home == file.name,
                        )
                    })
            });
            for (variant, question, argument, home) in listed.chain(read_whole).collect::<Vec<_>>()
            {
                if home || ledger.module_excused(krate, file, "tests_variant", argument) {
                    continue;
                }
                ledger.refuse(
                    "tests_variant",
                    format!(
                        "{}:{}: {variant} tested for where its question answers: {question}",
                        file.name,
                        text::line_of(&file.code, at)
                    ),
                );
            }
        }
    }
}

/// The patterns of the tests for one variant in a text: what `matches!`
/// tests, after its first entry, and what a `let` binds, up to its `=`.
fn tested_patterns(text: &str) -> Vec<(usize, &str)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    for (at, _) in text.match_indices("matches!(") {
        let open = at + "matches!".len();
        let close = closing(bytes, open) - 1;
        let mut depth = 0;
        let comma = (open + 1..close).find(|&index| {
            match bytes[index] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth -= 1,
                _ => {}
            }
            depth == 0 && bytes[index] == b','
        });
        if let Some(comma) = comma {
            found.push((at, &text[comma..close]));
        }
    }
    for (at, _) in text.match_indices("let ") {
        if at > 0 && is_word(bytes[at - 1]) {
            continue;
        }
        let mut depth = 0;
        let mut end = None;
        for index in at + 4..bytes.len() {
            match bytes[index] {
                b'(' | b'[' | b'{' => depth += 1,
                b')' | b']' | b'}' => depth -= 1,
                b';' if depth <= 0 => break,
                b'=' if depth == 0
                    && !matches!(bytes[index + 1], b'=' | b'>')
                    && !matches!(bytes[index - 1], b'=' | b'!' | b'<' | b'>') =>
                {
                    end = Some(index);
                    break;
                }
                _ => {}
            }
        }
        if let Some(end) = end {
            found.push((at, &text[at..end]));
        }
    }
    found
}

/// The variants of the enum `name` declared at `at`, each as its path,
/// `Enum::Variant`.
fn variants_of(code: &str, at: usize, name: &str) -> Vec<String> {
    let Some(open) = code[at..].find('{') else {
        return Vec::new();
    };
    let start = at + open + 1;
    let mut depth = 1;
    let mut variants = Vec::new();
    let mut word = String::new();
    for character in code[start..].chars() {
        match character {
            '{' | '(' | '[' | '<' => depth += 1,
            '>' if depth > 1 => depth -= 1,
            '}' | ')' | ']' => {
                depth -= 1;
                if depth == 0 {
                    break;
                }
            }
            _ => {}
        }
        if depth == 1 && (character.is_alphanumeric() || character == '_') {
            word.push(character);
        } else if depth >= 1 && !word.is_empty() {
            if word.starts_with(char::is_uppercase) {
                variants.push(format!("{name}::{word}"));
            }
            word.clear();
        }
    }
    variants
}

/// Whether a pattern names the path `variant` whole: a variant whose
/// name begins another's, as `Form::Function` begins
/// `Form::FunctionType`, is not named by the other.
fn names(pattern: &str, variant: &str) -> bool {
    let bytes = pattern.as_bytes();
    pattern.match_indices(variant).any(|(at, _)| {
        let end = at + variant.len();
        (at == 0 || !is_word(bytes[at - 1])) && bytes.get(end).is_none_or(|&byte| !is_word(byte))
    })
}
