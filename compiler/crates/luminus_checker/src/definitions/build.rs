//! The walk of a build's copies, a step of the build with a check of its
//! own (`luminus_rules`, `copies/build.rs`), taken once every file of the
//! run is checked. Its roots are `main` and each `public` definition of
//! the root module (`language/compilation.md`, Symbols), each in a block
//! that stood, `main` first and the others in the order of the file; the
//! rules say which of them is a symbol. A copy that stops is said at the
//! name of the root whose walk met it, naming the root and the copy
//! (`luminus_checker_report`, `copies.rs`, `built_said`). A check that is
//! no build takes no such step.
//!
//! Time: the names of the root module once, and the walk. Space: the
//! roots, and the copies written.

use std::sync::Arc;

use luminus_abstract_syntax::Statement;
use luminus_checker_state::checker::Checker;
use luminus_diagnostics::Diagnostic;
use luminus_names::names::{At, ExternalSymbol, Names, Place, Program, Stands};
use luminus_rules::terms::Block;
use luminus_rules::{Admissions, Check, Limits, Region, Root};

use crate::definitions::root_module::MAIN;

/// What the walk of a build gave: what it said, at places of the root
/// module, each C function a copy calls, for the table of the run, and
/// the copies written, none where a copy stopped or nothing was walked.
pub struct Built {
    pub diagnostics: Vec<Diagnostic<Place>>,
    pub symbols: Vec<ExternalSymbol>,
    pub copies: Option<Arc<luminus_rules::Copies>>,
}

/// Walks the copies of a build from its roots, given the statements and
/// the names of its root module, the modules of the run and whether
/// each block of the root module stood: a root in a block that did not
/// stand is none, its errors said there.
#[must_use]
pub fn check_build<'s>(
    statements: &'s [Statement<'s>],
    (names, program): (&'s Names, &'s Program),
    limits: Limits,
    admissions: &'s mut Admissions,
    stood: impl Fn(&Arc<Block>) -> bool,
) -> Built {
    let roots = roots_of(statements, names, stood);
    let Some((_, first, _)) = roots.first() else {
        return Built {
            diagnostics: Vec::new(),
            symbols: Vec::new(),
            copies: None,
        };
    };
    let mut rules_check = Check::new(
        Region::new(),
        limits,
        luminus_universe_levels::LeastRanks::new(limits.steps),
        luminus_rules::InForceForBlock {
            rules: names.rules_in_force(program),
            rows: names.rows_in_force(program),
        },
    );
    let errors_said = rules_check
        .errors_said()
        .expect("a check made now has lent nothing");
    let mut checker = Checker::new(
        rules_check,
        (statements, statements[first.statement() as usize]),
        (names, program),
        (admissions, errors_said),
        &luminus_checker_search::table::DECIDED,
    );
    let walked = checker
        .rules
        .build_walked(&roots.iter().map(|(root, ..)| *root).collect::<Vec<_>>());
    let named: Vec<(Place, String)> = roots
        .into_iter()
        .map(|(_, place, name)| (place, name))
        .collect();
    let copies = luminus_checker_report::copies::built_said(&mut checker, walked, &named);
    let (_, ended) = checker.into_ended();
    Built {
        diagnostics: ended.diagnostics,
        symbols: ended.symbols,
        copies,
    }
}

/// The roots of the build, each with the place of its name and the name:
/// `main` first, then each `public` definition of the root module in the
/// order of its names, each member once. O(the names of the module).
fn roots_of<'s>(
    statements: &'s [Statement<'s>],
    names: &'s Names,
    stood: impl Fn(&Arc<Block>) -> bool,
) -> Vec<(Root<'s>, Place, String)> {
    let mut roots: Vec<(Root<'s>, Place, String)> = Vec::new();
    let main = names.entries().get(MAIN).map(|named| (MAIN, named));
    let public = names
        .entries()
        .iter()
        .filter(|(_, named)| named.public())
        .map(|(name, named)| (name.as_str(), named));
    for (name, named) in main.into_iter().chain(public) {
        let Stands::Member(block, member) = &named.stands else {
            continue;
        };
        if !names.holds(Arc::as_ptr(block) as usize)
            || !stood(block)
            || roots
                .iter()
                .any(|(root, ..)| Arc::ptr_eq(root.block, block) && root.member == *member)
        {
            continue;
        }
        let statement = statements[named.statement as usize];
        let Some(written) = luminus_names::blocks::written(statement)
            .into_iter()
            .find(|written| statement.text(*written) == name)
        else {
            continue;
        };
        roots.push((
            Root {
                block,
                member: *member,
                main: name == MAIN,
            },
            Place::new(named.statement, At::Text(written.text())),
            name.to_owned(),
        ));
    }
    roots
}
