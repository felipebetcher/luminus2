//! The layers of the checker and of the rules are one chain of
//! dereference, each a struct marked where it is declared,
//! `// tidy(layer): <what it holds>`, in the crate that defines it. A
//! method call on a layer takes the first method of its name it can see
//! down the chain, and a method it cannot see, private to another crate,
//! is passed over for one further down: so a name is a method of one
//! layer, or of one trait on several (as the parts of an attempt each
//! layer says through `CheckerLayer` and `OwnFields`, or `CheckpointPart`
//! and `Ends` in the rules), or of a trait each method of which is the
//! method of the same name of a layer below, called by its path, marked
//! where it is declared, `// tidy(mirror): <why>`: a call taken for one is
//! taken for the other, which it is. A method named as another layer's is
//! refused.
//!
//! Time: O(the bytes of the sources), and O(the layers times the traits)
//! for the blanket `impl`s.

use crate::marks::Ledger;
use crate::text::{self, closing, is_word};
use crate::workspace::{Group, Workspace};
use std::collections::{BTreeMap, BTreeSet};

/// The name of the type or trait declared on a line: the word after
/// `keyword`.
fn declared(line: &str, keyword: &str) -> Option<String> {
    let at = text::starts(line, keyword).into_iter().next()?;
    let name = text::word_at(line, at + keyword.len());
    (!name.is_empty()).then(|| name.to_owned())
}

/// Each layer, by the group of its crate and its name.
pub(crate) fn layers(workspace: &Workspace) -> Vec<(Group, String)> {
    marked(workspace, "layer", "struct ")
        .into_iter()
        .map(|(group, _, name)| (group, name))
        .collect()
}

/// What the marks of a rule stand above, a declaration of `keyword`: the
/// group and the crate of each, and its name.
fn marked(workspace: &Workspace, rule: &str, keyword: &str) -> Vec<(Group, String, String)> {
    let mut found = Vec::new();
    for (krate, file) in workspace.files() {
        for mark in &file.marks {
            let Some(item) = mark.item.filter(|_| mark.rule == rule) else {
                continue;
            };
            let line = file.code[item..].lines().next().unwrap_or("");
            if let Some(name) = declared(line, keyword) {
                found.push((krate.group, krate.name.clone(), name));
            }
        }
    }
    found
}

pub(crate) fn check(workspace: &Workspace, ledger: &mut Ledger) {
    // The marks are taken where they stand above what they name.
    for (rule, keyword) in [("layer", "struct "), ("mirror", "trait ")] {
        for (krate, file) in workspace.files() {
            for mark in &file.marks {
                let Some(item) = mark.item.filter(|_| mark.rule == rule) else {
                    continue;
                };
                let line = file.code[item..].lines().next().unwrap_or("");
                if declared(line, keyword).is_some() {
                    ledger.excused(krate, file, item, rule, "");
                }
            }
        }
    }
    let chain: Vec<(String, String)> = marked(workspace, "layer", "struct ")
        .into_iter()
        .map(|(_, krate, name)| (krate, name))
        .collect();
    let mirrors: Vec<String> = marked(workspace, "mirror", "trait ")
        .into_iter()
        .map(|(_, _, name)| format!("trait {name}"))
        .collect();
    struct Source<'w> {
        krate: &'w str,
        name: &'w str,
        text: &'w str,
    }
    let sources: Vec<Source> = workspace
        .files()
        .map(|(krate, file)| Source {
            krate: &krate.name,
            name: &file.name,
            text: &file.code,
        })
        .collect();
    let word_after = |text: &str, at: usize| -> String { text::word_at(text, at).to_owned() };
    // The types each crate defines, and the methods of each trait.
    let mut defined: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut traits: BTreeMap<String, Vec<Vec<String>>> = BTreeMap::new();
    for source in &sources {
        for keyword in ["struct ", "enum "] {
            for (at, _) in source.text.match_indices(keyword) {
                if at > 0 && is_word(source.text.as_bytes()[at - 1]) {
                    continue;
                }
                let name = word_after(source.text, at + keyword.len());
                defined.entry(source.krate).or_default().insert(name);
            }
        }
        for (at, _) in source.text.match_indices("trait ") {
            if at > 0 && is_word(source.text.as_bytes()[at - 1]) {
                continue;
            }
            let name = word_after(source.text, at + "trait ".len());
            let rest = &source.text[at..];
            let Some(open) = rest.find(['{', ';']) else {
                continue;
            };
            if rest.as_bytes()[open] == b';' || name.is_empty() {
                continue;
            }
            let open = at + open;
            let close = closing(source.text.as_bytes(), open);
            traits
                .entry(name)
                .or_default()
                .push(receiver_methods(source.text, open, close));
        }
    }
    // A trait implemented on a layer is named once in the workspace, so
    // its name says which it is.
    let methods_of = |trait_: &str, own: Vec<String>| -> Vec<String> {
        let mut all = own;
        if let Some([defaults]) = traits.get(trait_).map(Vec::as_slice) {
            all.extend(defaults.iter().cloned());
        }
        all
    };
    let layer = |krate: &str, type_: &str, trait_: bool| -> Option<&str> {
        let (home, name) = chain.iter().find(|(_, name)| name == type_)?;
        let ours = krate == home;
        let another = defined
            .get(krate)
            .is_some_and(|types| types.contains(type_));
        (ours || (trait_ && !another)).then_some(name.as_str())
    };
    // Each method on each layer, by whose it is: `inherent` or the trait.
    let mut on: BTreeMap<String, BTreeSet<(&str, String)>> = BTreeMap::new();
    let mut implements: BTreeMap<&str, BTreeSet<String>> = BTreeMap::new();
    let mut blankets = Vec::new();
    let mut in_macro = Vec::new();
    let mut invoked = Vec::new();
    for source in &sources {
        let text = &source.text;
        let macro_body = text.find("macro_rules! layer ").map(|at| {
            let open = at + text[at..].find('{').unwrap_or(0);
            (open, closing(text.as_bytes(), open))
        });
        for (generics, trait_, type_, open, close) in impl_headers(text) {
            let methods = receiver_methods(text, open, close);
            if macro_body.is_some_and(|(start, end)| start < open && open < end) {
                if type_ == "$upper" {
                    in_macro.push((trait_, methods));
                }
                continue;
            }
            let generic = generics.contains(&format!("{type_}:"));
            if generic {
                blankets.push((generics, trait_, type_, methods));
                continue;
            }
            let Some(layer) = layer(source.krate, &type_, trait_.is_some()) else {
                continue;
            };
            match trait_ {
                Some(trait_) => {
                    for method in methods_of(&trait_, methods) {
                        on.entry(method)
                            .or_default()
                            .insert((layer, format!("trait {trait_}")));
                    }
                    implements.entry(layer).or_default().insert(trait_);
                }
                None => {
                    for method in methods {
                        on.entry(method)
                            .or_default()
                            .insert((layer, format!("inherent, {}", source.name)));
                    }
                }
            }
        }
        for (at, _) in text.match_indices("layer!(") {
            invoked.push(word_after(text, at + "layer!(".len()));
        }
    }
    for type_ in &invoked {
        let Some((_, layer)) = chain.iter().find(|(_, name)| name == type_) else {
            continue;
        };
        let layer = layer.as_str();
        for (trait_, methods) in &in_macro {
            let Some(trait_) = trait_ else { continue };
            for method in methods_of(trait_, methods.clone()) {
                on.entry(method)
                    .or_default()
                    .insert((layer, format!("trait {trait_}")));
            }
            implements.entry(layer).or_default().insert(trait_.clone());
        }
    }
    // A blanket impl over a bound is on each layer that has the bound.
    loop {
        let mut grew = false;
        for (generics, trait_, type_, methods) in &blankets {
            let Some(trait_) = trait_ else { continue };
            let bound_at = generics.find(&format!("{type_}:")).unwrap_or(0) + type_.len() + 1;
            let bound = word_after(
                generics,
                bound_at + generics[bound_at..].len() - generics[bound_at..].trim_start().len(),
            );
            for (_, layer) in &chain {
                let layer = layer.as_str();
                let has = implements
                    .get(layer)
                    .is_some_and(|all| all.contains(&bound));
                if has && implements.entry(layer).or_default().insert(trait_.clone()) {
                    grew = true;
                    for method in methods_of(trait_, methods.clone()) {
                        on.entry(method)
                            .or_default()
                            .insert((layer, format!("trait {trait_}")));
                    }
                }
            }
        }
        if !grew {
            break;
        }
    }
    let mut clashes = Vec::new();
    for (method, owners) in &on {
        let owners: BTreeSet<&(&str, String)> = owners
            .iter()
            .filter(|(_, whose)| !mirrors.contains(whose))
            .collect();
        let layers: BTreeSet<&str> = owners.iter().map(|(layer, _)| *layer).collect();
        let whose: BTreeSet<&str> = owners
            .iter()
            .map(|(_, whose)| whose.split(',').next().unwrap_or(""))
            .collect();
        // One layer's own method with its mirror for the layers above it
        // (`<Layer>ForRules`), or one trait's on every layer.
        let one_trait = whose.len() == 1 && whose.iter().all(|whose| whose.starts_with("trait "));
        if layers.len() > 1 && !one_trait {
            let listed: Vec<String> = owners
                .iter()
                .map(|(layer, whose)| format!("{layer} ({whose})"))
                .collect();
            clashes.push(format!("{method}: {}", listed.join(", ")));
        }
    }
    let defined_twice: Vec<&String> = implements
        .values()
        .flatten()
        .filter(|trait_| traits.get(*trait_).is_some_and(|all| all.len() > 1))
        .collect();
    for clash in clashes {
        ledger.refuse(
            "layer",
            format!("a name that is a method of two layers of the chain, other than one trait's: {clash}"),
        );
    }
    for trait_name in defined_twice {
        ledger.refuse(
            "layer",
            format!("`{trait_name}`, a trait of a layer named twice in the workspace"),
        );
    }
}

/// The methods with a receiver at the top level of the block `open..close`
/// of a text, in order.
fn receiver_methods(text: &str, open: usize, close: usize) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut depth = 0_usize;
    let mut at = open;
    while at < close {
        match bytes[at] {
            b'{' => depth += 1,
            b'}' => depth = depth.saturating_sub(1),
            b'f' if depth == 1
                && text[at..].starts_with("fn ")
                && (at == 0 || !is_word(bytes[at - 1])) =>
            {
                let name: String = text[at + 3..]
                    .chars()
                    .take_while(|character| is_word(*character as u8))
                    .collect();
                let after = &text[at + 3 + name.len()..];
                let parameters = after.find('(').map_or("", |paren| &after[paren + 1..]);
                let mut receiver = parameters.trim_start().trim_start_matches('&').trim_start();
                if receiver.starts_with('\'') {
                    receiver = receiver
                        .trim_start_matches(|c: char| c == '\'' || is_word(c as u8))
                        .trim_start();
                }
                let receiver = receiver
                    .strip_prefix("mut ")
                    .unwrap_or(receiver)
                    .trim_start();
                let is_self = receiver.starts_with("self")
                    && !receiver[4..].starts_with(|c: char| is_word(c as u8));
                if is_self && !name.is_empty() {
                    found.push(name);
                }
                at += 3;
                continue;
            }
            _ => {}
        }
        at += 1;
    }
    found
}

/// The last segment of a path, past its generics: `crate::layer::Layer<'s>`
/// is `Layer`.
fn last_segment(path: &str) -> &str {
    let path = path.trim().trim_start_matches('&').trim_start();
    let path = path.strip_prefix("mut ").unwrap_or(path);
    let path = path.split('<').next().unwrap_or("");
    path.rsplit("::").next().unwrap_or("").trim()
}

/// Each `impl` of a text: its generics, the trait it is of if any, the
/// type it is for, and the range of its body.
fn impl_headers(text: &str) -> Vec<(String, Option<String>, String, usize, usize)> {
    let bytes = text.as_bytes();
    let mut found = Vec::new();
    let mut from = 0;
    while let Some(at) = text[from..].find("impl") {
        let start = from + at;
        from = start + 4;
        if (start > 0 && is_word(bytes[start - 1]))
            || bytes.get(start + 4).is_some_and(|byte| is_word(*byte))
        {
            continue;
        }
        let Some(brace) = text[start..].find('{') else {
            break;
        };
        if text[start..start + brace].contains(';') {
            continue;
        }
        let open = start + brace;
        let header = text[start + 4..open].trim();
        let header = header.split(" where").next().unwrap_or(header).trim();
        let (generics, rest) = if header.starts_with('<') {
            let mut depth = 0_usize;
            let mut cut = header.len();
            for (index, character) in header.char_indices() {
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
            (header[..cut].to_owned(), header[cut..].trim())
        } else {
            (String::new(), header)
        };
        let (trait_, type_) = match rest.split_once(" for ") {
            Some((trait_, type_)) => (Some(last_segment(trait_).to_owned()), type_),
            None => (None, rest),
        };
        found.push((
            generics,
            trait_,
            last_segment(type_).to_owned(),
            open,
            closing(bytes, open),
        ));
    }
    found
}
