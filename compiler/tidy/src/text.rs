//! The text of a source as the scan reads it: comments, strings and
//! character literals blanked, and the items of the code with the bytes
//! each spans.
//!
//! The scan works by name within a file: a function is a `fn` and the
//! braces of its body, a method one inside an `impl`. An item is a line
//! that begins with the keyword of one (`fn`, `impl`, `struct`, `enum`,
//! `trait`, `const`, `static`, `mod`, `type`, `use`, a macro) and runs to
//! the `;` or the brace that closes it.
//!
//! Time: O(the bytes of a text) for each walk, and O(the items) for each
//! question of where a byte stands, over the items of its file.

/// Whether a byte can be part of a name.
pub(crate) fn is_word(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

/// The name that starts at `at`, empty where none does.
pub(crate) fn word_at(text: &str, at: usize) -> &str {
    let end = text[at..]
        .bytes()
        .position(|byte| !is_word(byte))
        .map_or(text.len(), |end| at + end);
    &text[at..end]
}

/// The places of `pattern` in `text`, each not preceded by a part of a
/// name.
pub(crate) fn starts(text: &str, pattern: &str) -> Vec<usize> {
    let bytes = text.as_bytes();
    text.match_indices(pattern)
        .map(|(at, _)| at)
        .filter(|&at| at == 0 || !is_word(bytes[at - 1]))
        .collect()
}

/// The line of a byte, from 1.
pub(crate) fn line_of(text: &str, at: usize) -> usize {
    text[..at].matches('\n').count() + 1
}

/// The text with every comment, string and character literal written as
/// spaces, so that braces and names are read where they are code. Each
/// byte keeps its place.
pub(crate) fn strip(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut out = bytes.to_vec();
    let mut at = 0;
    let blank = |out: &mut Vec<u8>, from: usize, to: usize| {
        for byte in &mut out[from..to] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    };
    while at < bytes.len() {
        match bytes[at] {
            b'/' if bytes.get(at + 1) == Some(&b'/') => {
                let end = text[at..].find('\n').map_or(bytes.len(), |end| at + end);
                blank(&mut out, at, end);
                at = end;
            }
            b'/' if bytes.get(at + 1) == Some(&b'*') => {
                let end = text[at + 2..]
                    .find("*/")
                    .map_or(bytes.len(), |end| at + 2 + end + 2);
                blank(&mut out, at, end);
                at = end;
            }
            b'r' if matches!(bytes.get(at + 1), Some(b'#' | b'"'))
                && (at == 0 || !is_word(bytes[at - 1])) =>
            {
                let hashes = bytes[at + 1..]
                    .iter()
                    .take_while(|byte| **byte == b'#')
                    .count();
                if bytes.get(at + 1 + hashes) != Some(&b'"') {
                    at += 1;
                    continue;
                }
                let close = format!("\"{}", "#".repeat(hashes));
                let start = at + 2 + hashes;
                let end = text[start..]
                    .find(&close)
                    .map_or(bytes.len(), |end| start + end + close.len());
                blank(&mut out, at, end);
                at = end;
            }
            b'"' => {
                let mut end = at + 1;
                while end < bytes.len() && bytes[end] != b'"' {
                    end += if bytes[end] == b'\\' { 2 } else { 1 };
                }
                blank(&mut out, at, (end + 1).min(bytes.len()));
                at = end + 1;
            }
            b'\'' => {
                // A character literal, and not a lifetime.
                let end = if bytes.get(at + 1) == Some(&b'\\') {
                    text[at + 2..].find('\'').map(|end| at + 2 + end + 1)
                } else if bytes.get(at + 2) == Some(&b'\'') {
                    Some(at + 3)
                } else {
                    None
                };
                match end {
                    Some(end) => {
                        blank(&mut out, at, end);
                        at = end;
                    }
                    None => at += 1,
                }
            }
            _ => at += 1,
        }
    }
    String::from_utf8(out).expect("blanking keeps the text whole")
}

/// The byte after the bracket that closes the one at `open`.
pub fn closing(bytes: &[u8], open: usize) -> usize {
    let (left, right) = match bytes[open] {
        b'{' => (b'{', b'}'),
        b'[' => (b'[', b']'),
        _ => (b'(', b')'),
    };
    let mut depth = 0;
    for (at, byte) in bytes.iter().enumerate().skip(open) {
        if *byte == left {
            depth += 1;
        } else if *byte == right {
            depth -= 1;
            if depth == 0 {
                return at + 1;
            }
        }
    }
    bytes.len()
}

/// Whether a function stands in an `impl` or a `trait`, or alone.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum Kind {
    Free,
    Method,
}

/// A function of a text: its name, where its line begins, and the range
/// of its body between its braces.
#[derive(Clone, Debug)]
pub(crate) struct Function {
    pub(crate) name: String,
    pub(crate) kind: Kind,
    pub(crate) line_start: usize,
    pub(crate) open: usize,
    pub(crate) close: usize,
}

/// The ranges of the bodies of the `impl`s of a text, each with the name
/// of the type it is for.
pub(crate) fn impl_types(text: &str) -> Vec<(usize, usize, String)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    for start in starts(text, "impl") {
        if bytes.get(start + 4).is_some_and(|byte| is_word(*byte)) {
            continue;
        }
        let Some(brace) = text[start..].find('{') else {
            break;
        };
        let open = start + brace;
        let header = &text[start + 4..open];
        let header = header.split(" where").next().unwrap_or(header);
        let target = header.rsplit(" for ").next().unwrap_or(header);
        let target = target.trim_start();
        // Past the generics of the `impl`, the last segment of the path.
        let target = if header.trim_start().starts_with('<') && !header.contains(" for ") {
            let mut depth = 0_usize;
            let mut cut = 0;
            for (index, character) in target.char_indices() {
                match character {
                    '<' => depth += 1,
                    '>' => {
                        depth -= 1;
                        if depth == 0 {
                            cut = index + 1;
                            break;
                        }
                    }
                    _ => {}
                }
            }
            &target[cut..]
        } else {
            target
        };
        let path = target.trim().split('<').next().unwrap_or("");
        let type_name = path.rsplit("::").next().unwrap_or("").trim().to_owned();
        found.push((open, closing(bytes, open), type_name));
    }
    found
}

/// The start of the line that holds a byte.
pub(crate) fn line_start(text: &str, at: usize) -> usize {
    text[..at].rfind('\n').map_or(0, |end| end + 1)
}

/// Each function of a text with the range of its body.
pub(crate) fn functions(text: &str) -> Vec<Function> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    for start in starts(text, "fn ") {
        let name = word_at(text, start + 3);
        if name.is_empty() {
            continue;
        }
        // The body is the first brace after the signature, unless a `;`
        // comes first: a declaration with no body. A `;` inside brackets
        // is the length of an array type.
        let mut brackets = 0_usize;
        let ends = bytes[start..].iter().position(|&byte| match byte {
            b'[' => {
                brackets += 1;
                false
            }
            b']' => {
                brackets = brackets.saturating_sub(1);
                false
            }
            b'{' | b';' => brackets == 0,
            _ => false,
        });
        let Some(end) = ends else {
            continue;
        };
        if bytes[start + end] == b';' {
            continue;
        }
        let open = start + end;
        found.push((name.to_owned(), line_start(text, start), open));
    }
    let impls: Vec<(usize, usize)> = impl_types(text)
        .into_iter()
        .map(|(open, close, _)| (open, close))
        .collect();
    found
        .into_iter()
        .map(|(name, line_start, open)| {
            let method = impls
                .iter()
                .any(|(left, right)| *left < open && open < *right);
            Function {
                name,
                kind: if method { Kind::Method } else { Kind::Free },
                line_start,
                open,
                close: closing(bytes, open),
            }
        })
        .collect()
}

/// An item of a text: where the line of its keyword begins, the byte past
/// its end, and whether it is a function.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Item {
    pub(crate) line_start: usize,
    pub(crate) end: usize,
    pub(crate) function: bool,
}

/// The keyword a line of code begins an item with, past its visibility
/// and its qualifiers, and where that keyword stands in the line.
pub(crate) fn item_keyword(line: &str) -> Option<(&str, usize)> {
    let indent = line.len() - line.trim_start().len();
    let mut rest = &line[indent..];
    let mut at = indent;
    loop {
        let skipped = if rest.starts_with("pub(") {
            rest.find(')').map(|end| end + 1)
        } else {
            ["pub ", "unsafe ", "async ", "extern ", "default "]
                .iter()
                .find(|qualifier| rest.starts_with(**qualifier))
                .map(|qualifier| qualifier.len())
        };
        let Some(skipped) = skipped else { break };
        at += skipped;
        rest = &line[at..];
        let blank = rest.len() - rest.trim_start().len();
        at += blank;
        rest = &line[at..];
    }
    if rest.starts_with("const fn ") {
        return Some(("fn", at + "const ".len()));
    }
    for keyword in [
        "fn", "impl", "struct", "enum", "union", "trait", "const", "static", "mod", "type", "use",
    ] {
        if rest.starts_with(keyword)
            && rest
                .as_bytes()
                .get(keyword.len())
                .is_some_and(|byte| !is_word(*byte))
        {
            return Some((keyword, at));
        }
    }
    // A macro, by its path: `name!` or `crate::name!`.
    let mut path = 0;
    loop {
        let name = word_at(rest, path);
        if name.is_empty() {
            return None;
        }
        path += name.len();
        if rest[path..].starts_with("::") {
            path += 2;
        } else {
            return rest[path..].starts_with('!').then_some(("macro", at));
        }
    }
}

/// Each item of a text, in the order of their lines. A field of a struct
/// is no item.
pub(crate) fn items(text: &str) -> Vec<Item> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut line_start = 0;
    for line in text.split_inclusive('\n') {
        let start = line_start;
        line_start += line.len();
        let Some((keyword, at)) = item_keyword(line) else {
            continue;
        };
        // The end: the `;` or the brace that closes the first one, outside
        // parentheses and square brackets.
        let mut depth = 0_usize;
        let mut end = bytes.len();
        let mut index = start + at;
        while index < bytes.len() {
            match bytes[index] {
                b'(' | b'[' => depth += 1,
                b')' | b']' => depth = depth.saturating_sub(1),
                b';' if depth == 0 => {
                    end = index + 1;
                    break;
                }
                b'{' if depth == 0 => {
                    end = closing(bytes, index);
                    break;
                }
                _ => {}
            }
            index += 1;
        }
        found.push(Item {
            line_start: start,
            end,
            function: keyword == "fn",
        });
    }
    found
}

/// The item a byte is said to stand in: the innermost function around
/// it, its signature with it, and where none is, the innermost item.
pub(crate) fn standing_in(items: &[Item], at: usize) -> Option<Item> {
    let around = items
        .iter()
        .filter(|item| item.line_start <= at && at < item.end);
    let innermost = |item: &&Item| item.end - item.line_start;
    around
        .clone()
        .filter(|item| item.function)
        .min_by_key(innermost)
        .or_else(|| around.min_by_key(innermost))
        .copied()
}
