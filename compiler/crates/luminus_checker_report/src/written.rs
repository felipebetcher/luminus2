//! What the source writes, read where a message quotes it or a fix
//! writes over it: the origin of a node (`luminus_abstract_syntax`, `origin.rs`),
//! which no rule reads.
//!
//! Time: O(the length of the tokens read). Space: the text made.
//!
//! tidy(reads_origin): what reports: where a part was written, to quote it as written

use luminus_abstract_syntax::{Node, Statement};

/// A part as written, from its first token to its last.
#[must_use]
pub fn text<'s>(statement: Statement<'s>, node: Node) -> &'s str {
    statement.origin().node_text(node)
}

/// The first token written of a part.
#[must_use]
pub fn first<'s>(statement: Statement<'s>, node: Node) -> &'s str {
    statement.origin().first_text(node)
}

/// The tokens of a part, one space between two.
#[must_use]
pub fn spaced(statement: Statement<'_>, node: Node) -> String {
    let tokens: Vec<&str> = statement
        .origin()
        .tokens(node)
        .map(|(text, _)| text)
        .collect();
    tokens.join(" ")
}

/// A part of the source as its name is written: its tokens with one space
/// where the source has any, none after `(` or `[` nor before `)`, `]` or
/// `,`, and no `,` before a closing bracket (`language/syntax.md`,
/// Blocks). The program cannot write the name, since it is no identifier.
#[must_use]
pub fn as_written(statement: Statement<'_>, node: Node) -> String {
    let tokens: Vec<_> = statement.origin().tokens(node).collect();
    let mut text = String::new();
    let mut before: Option<(&str, u32)> = None;
    for (at, (written, bytes)) in tokens.iter().enumerate() {
        let written = *written;
        let closes = matches!(written, ")" | "]");
        if written == ","
            && tokens
                .get(at + 1)
                .is_some_and(|(next, _)| matches!(*next, ")" | "]"))
        {
            continue;
        }
        if let Some((last, end)) = before
            && end < bytes.start
            && !matches!(last, "(" | "[")
            && !closes
            && written != ","
        {
            text.push(' ');
        }
        text.push_str(written);
        before = Some((written, bytes.end));
    }
    text
}
