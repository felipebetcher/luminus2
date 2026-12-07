//! The roles a part of the checker names. A list keyed by role stays a
//! list: a move rewrites none of it.
//!
//! - The search for tokens names no role but those of `TOKEN_ROLES`, in
//!   the crate that opts in at its root, `//! tidy(scope token_roles)`.
//! - The deciders of `Valid`, `Kept` and `Bounded` name no role but those
//!   of `VALID_ROLES`, in the module that opts in at its top,
//!   `//! tidy(scope valid_roles)`.
//! - A member is mentioned by its role as a part (`roles.rs`,
//!   `role_mention`) only in a module that says, at its top, the rule that
//!   takes each part, `//! tidy(mentions_role): <why>`; a reader that has
//!   none mentions it through `library::mentioned`, whose module says it. A part no rule
//!   takes is read where the walk stood, so a mention of an erased member,
//!   as `Equal`, made for its value alone is one used where code runs: the
//!   value alone is `library::value`, which gives the part up once its value is
//!   read (`computed_value`).
//!
//! Time: O(the bytes of the sources).

use crate::marks::Ledger;
use crate::workspace::Workspace;

/// The roles the search for tokens names, each with why. A move is a
/// call through an instance of a trait (`language/tokens.md`, The moves),
/// so the search names no token former but those of the cut built into
/// the rules, and a former the search would handle by its name is refused
/// until it is a line.
#[rustfmt::skip]
const TOKEN_ROLES: &[(&str, &str)] = &[
    ("EveryNaturalIsAccessible", "the fuel a call of a join point passes from outside its body (`fuel.rs`, `at_call`)"),
    ("Contents", "a list of cells seen as the array expected where a part meets its type (`checked.rs`, `cells_where_array`)"),
    ("ArrayLength", "the length of the array a list of cells is seen as where a part meets its type (`checked.rs`, `sized`)"),
    ("EqualContentsGiveEqualArrays", "the equation of two arrays a piece of a mend is cast along, from that of their lists (`sliced.rs`, `cast_to_cells`)"),
    ("Pointer", "the address of a field and of a view, which the cut and the mend read (`pieces.rs`)"),
    ("NamedPiece", "the family of the pieces of an access, whose fields the cut names (`pieces.rs`)"),
    ("List", "the pieces a shell names as taken, in the family of an access (`pieces.rs`)"),
    ("Option", "the piece a shell keeps, in the family of an access (`pieces.rs`)"),
    ("PartProduct", "the arithmetic of parts"),
    ("Equal", "the equation a default branch excludes, written in the motive of a `match` (`motives.rs`)"),
    ("Access", "the access, whose cut by field and mend are the rules'"),
    ("Shell", "what the rules' cut of an access, or of a token through `Shelled`, leaves"),
    ("Content", "what a cell holds, which a request asks of an access"),
    ("FullContentIsInitialized", "a content shown full opened to `.Initialized` of its value before its access is cut by field (`address.rs`, `opened`)"),
    ("PartBottom", "the arithmetic of parts"),
    ("PartFraction", "the arithmetic of parts"),
    ("PartHalf", "the arithmetic of parts"),
    ("PartLess", "the arithmetic of parts"),
    ("PartRest", "the arithmetic of parts"),
    ("PartTop", "the arithmetic of parts"),
    ("Natural", "a closed number of the arithmetic of parts"),
    ("Fractional", "the trait a token splits and joins through"),
    ("Divisible", "the trait a token is cut by field and mended through, with no shell"),
    ("Shelled", "the trait a token is cut by field through as an access is, with a shell"),
    ("Forgettable", "the trait a token is forgotten through"),
    ("Sliceable", "the trait a token of an array is cut by range and by cell through"),
    ("AtOffset", "the address of a range, which the mend of an array writes"),
    ("Take", "the content of a piece of an array (memory.md, At an index)"),
    ("Drop", "the content of a piece of an array (memory.md, At an index)"),
    ("ContentAt", "the content of a cell of an array (memory.md, At an index)"),
    ("Update", "the content of an array mended with a cell changed (memory.md, At an index)"),
    ("Append", "the content of an array mended with a range changed (memory.md, At an index)"),
    ("Replicate", "the cells of an array that is .Uninitialized, each .Uninitialized"),
    ("TruncatedDifference", "the count of what is left of an array past a piece"),
    ("NaturalSum", "the end of a range of an array, its start and its count added (`relation.rs`, `sliced.rs`)"),
    ("Array", "the role whose row names `List`, which a cut of an array proves played (`sliced.rs`)"),
    ("Reinterpretable", "the trait a token of a cell is seen as its bytes and back through"),
    ("BytesOf", "the address of the bytes of a cell, which a narrower cell's way back mends"),
    ("Byte", "the cells of the bytes of a cell, at whose range a narrower cell's bytes are cast"),
    ("Retype", "the address of the first bytes of a cell, where a narrower cell is cut"),
    ("NaturalLessOrEqual", "that a narrower cell is no larger than the bytes it is seen over"),
    ("NaturalLess", "that a range or a cell stands below another, the goal two addresses are told apart by (`relation.rs`)"),
    ("Freezable", "the trait a token is frozen and thawed through"),
    ("TextAddress", "an address in read-only static data, which has its fact"),
    ("TextFrozen", "the fact of a string literal"),
    ("ConstantAddress", "an address in read-only static data, which has its fact"),
    ("ConstantFrozen", "the fact of a constant"),
    ("Empty", "the contradiction that answers where no token does"),
    ("Not", "the negation of a hypothesis the search reads"),
];
/// The roles the deciders of `Valid`, `Kept` and `Bounded` name
/// (`luminus_checker_propositions`), each with why: the formers and the
/// definitions a value is made of, which the walk reads by shape or
/// builds, and the lemmas it still reads by role. A lemma is no shape: a
/// fact the hole needs is a rule of the library the decided procedures
/// read, so a lemma named anew is refused until it is a line.
#[rustfmt::skip]
const VALID_ROLES: &[(&str, &str)] = &[
    ("Valid", "the goal, and the constructor the proof is made with"),
    ("Kept", "the goal, and its two constructors"),
    ("Bounded", "the goal of the bound of a value"),
    ("HeldBounded", "the bound of a value in hand, which the rules check of one alone"),
    ("ToBytes", "the bytes of a value, read where they are its own"),
    ("LayoutOf", "the layout the walk reads the value by"),
    ("SizeOf", "the size of a layout, the length the bytes owe"),
    ("Reinterpretable", "the role whose row names `LayoutOf`, `SizeOf` and `Valid`, which a cell seen as its bytes proves played"),
    ("Natural", "the numbers of places and counts the walk writes"),
    ("List", "the list of the bytes read, built of its constructors"),
    ("Content", "a cell of an array, `.Initialized` of its value"),
    ("Contents", "the stretch `contents(numbers(values))`, read by shape"),
    ("Numbers", "the stretch, read by shape"),
    ("Number", "a byte that is a number, read by shape"),
    ("Piece", "a byte that is a piece of an address, read by shape"),
    ("AddressAs", "an address read from its pieces at another type"),
    ("FromNumbers", "an integer made of the numbers of its bytes"),
    ("FixedIntegerBytes", "the word of an integer, the equation of its bytes stated"),
    ("Take", "a window of the bytes or of the stretch"),
    ("Drop", "a window of the bytes or of the stretch"),
    ("NumberAt", "a `Byte` of the stretch at its index"),
    ("CellsAsArray", "an array read cell by cell, seen as the array"),
    ("NumbersAtReadAsInteger", "a lemma: an integer read from the stretch at an index"),
    ("NumberAtReadsAsByte", "a lemma: a `Byte` read from the stretch at an index"),
];

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    for (scope, listed) in [("token_roles", TOKEN_ROLES), ("valid_roles", VALID_ROLES)] {
        let mut named: Vec<String> = Vec::new();
        for (krate, file) in workspace.files() {
            if !ledger.opted_in(krate, file, scope) {
                continue;
            }
            let mut rest = file.code.as_str();
            while let Some(at) = rest.find("Role::") {
                rest = &rest[at + "Role::".len()..];
                let role = crate::text::word_at(rest, 0);
                if !named.iter().any(|known| known == role) {
                    named.push(role.to_owned());
                }
            }
        }
        if named.is_empty() {
            ledger.refuse(scope, format!("no module opts into `{scope}`"));
        }
        for role in &named {
            if !listed.iter().any(|(listed, _)| listed == role) {
                ledger.refuse(scope, format!("`Role::{role}` is named and not listed"));
            }
        }
        for (role, _) in listed {
            if !named.iter().any(|named| named == role) {
                ledger.refuse(scope, format!("`{role}` is listed and not named"));
            }
        }
    }
    for (krate, file) in workspace.files() {
        let code = &file.code;
        let calls =
            code.matches("role_mention(").count() - code.matches("fn role_mention(").count();
        if calls > 0 && !ledger.module_excused(krate, file, "mentions_role", "") {
            ledger.refuse(
                "mentions_role",
                format!(
                    "{}: `role_mention` with no mark `//! tidy(mentions_role)` at the top of the \
                     module",
                    file.name
                ),
            );
        }
    }
}
