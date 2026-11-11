//! The grouping of the statements of a file into blocks.
//!
//! One cycle of forward declarations, with each statement between a
//! declaration and its definition that mentions the cycle, is one block;
//! any other top-level statement is a block of its own
//! (`language/theory.md`, Universes). A statement mentions the cycle when
//! one of its tokens is a name the cycle declares or defines. So a
//! statement whose local hides such a name joins a cycle it does not
//! mention: the exact answer needs the scope of every binding form, which
//! comes with the forms.
//!
//! The blocks come in an order in which each stands after those it
//! mentions: by the last statement of each, since a statement between that
//! does not join a cycle is whole before the cycle ends.
//!
//! Time: O(the tokens of the file), each statement read once for each
//! cycle it stands inside. Space: the names of one cycle.

use std::collections::{HashMap, HashSet};

use luminus_syntax::{Statement, StatementForm, TokenKind};

/// The statements of one block, by their place in the file, in order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlockSource {
    pub statements: Vec<u32>,
}

enum Role<'s> {
    Declares(&'s str),
    Defines(&'s str),
    Other,
}

fn role(statement: Statement<'_>) -> Role<'_> {
    match statement.statement(statement.root()) {
        StatementForm::Declaration { name, .. } => Role::Declares(statement.token_text(name)),
        StatementForm::Definition { name, .. } | StatementForm::External { name, .. } => {
            Role::Defines(statement.token_text(name))
        }
        _ => Role::Other,
    }
}

fn mentions(statement: Statement<'_>, names: &HashSet<&str>) -> bool {
    (0..statement.token_count(statement.root())).any(|index| {
        let token = luminus_syntax::Token::from_index(index);
        statement.token_kind(token) == TokenKind::Name
            && names.contains(statement.token_text(token))
    })
}

/// The blocks of a file, each after those it mentions.
#[must_use]
pub fn blocks(statements: &[Statement<'_>]) -> Vec<BlockSource> {
    // Where each name is first defined.
    let mut definitions: HashMap<&str, usize> = HashMap::new();
    for (index, statement) in statements.iter().enumerate() {
        if let Role::Defines(name) = role(*statement) {
            definitions.entry(name).or_insert(index);
        }
    }
    let mut taken = vec![false; statements.len()];
    let mut found = Vec::new();
    for first in 0..statements.len() {
        if taken[first] {
            continue;
        }
        taken[first] = true;
        let mut members = vec![first as u32];
        if let Role::Declares(name) = role(statements[first]) {
            let mut names = HashSet::from([name]);
            let mut end = definitions.get(name).copied().filter(|at| *at > first);
            let mut next = first + 1;
            while end.is_some_and(|end| next <= end) {
                let statement = statements[next];
                if !taken[next] && mentions(statement, &names) {
                    taken[next] = true;
                    members.push(next as u32);
                    match role(statement) {
                        Role::Declares(name) => {
                            names.insert(name);
                            let defined = definitions.get(name).copied();
                            end = end.max(defined.filter(|at| *at > next));
                        }
                        Role::Defines(name) => {
                            names.insert(name);
                        }
                        Role::Other => {}
                    }
                }
                next += 1;
            }
        }
        found.push(BlockSource {
            statements: members,
        });
    }
    found.sort_by_key(|block| block.statements.last().copied());
    found
}
