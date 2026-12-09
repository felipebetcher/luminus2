//! The C of prototypes, and the `declare` lines `clang` writes for them
//! compared with the emitter's, read as the ABI: the facts both may
//! write of a value (`noundef`, `dead_on_unwind`, `writable`, `noalias`)
//! are dropped; the type of a `byval` or `sret` copy is read as its
//! bytes, which a `_Static_assert` of each struct's size and alignment
//! holds to the language's layout; and a result of a struct type is read
//! as the struct of its scalars, the one alone as itself, which LLVM
//! gives back in the same registers. Read by the tests of the emitter
//! (`c_abi.rs`) and of the run (`luminus_cli`, `check.rs`).

use luminus_backend::code::Program;
use luminus_backend::llvm::llvm_text;
use luminus_backend::target::triple;
use luminus_copies::{CType, Prototype};
use luminus_structures::Map;
use luminus_target::Target;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

/// What every C file starts with: the integers, and the C vector of each
/// size the language names for the target.
pub(crate) fn c_prelude(target: Target) -> &'static str {
    match target {
        Target::Arm64Apple => {
            "#include <stdint.h>\n#include <arm_neon.h>\ntypedef uint32x2_t V8;\ntypedef uint32x4_t V16;"
        }
        Target::X86_64Linux => {
            "#include <stdint.h>\n\
             typedef long long V8 __attribute__((__vector_size__(8), __aligned__(8)));\n\
             typedef long long V16 __attribute__((__vector_size__(16), __aligned__(16)));"
        }
    }
}

/// The size and alignment of a C type, as the language lays it out.
pub(crate) fn size_align(c_type: &CType) -> (u64, u64) {
    match c_type {
        CType::Number { bytes, .. } | CType::Float { bytes } => {
            (u64::from(*bytes), u64::from(*bytes))
        }
        CType::Byte => (1, 1),
        CType::Address => (8, 8),
        CType::Vector {
            lane_bytes, count, ..
        } => {
            let size = u64::from(*lane_bytes) * count;
            (size, size.min(16))
        }
        CType::Array(element, count) => {
            let (size, align) = size_align(element);
            (size * count, align)
        }
        CType::Unaligned(inner) => (size_align(inner).0, 1),
        CType::Record(fields) => {
            let (mut end, mut align) = (0_u64, 1_u64);
            for field in fields {
                let (size, field_align) = size_align(field);
                end = end.div_ceil(field_align) * field_align + size;
                align = align.max(field_align);
            }
            (end.div_ceil(align) * align, align)
        }
        CType::Variant { size, align, .. } => (*size, *align),
    }
}

/// The C of the prototypes, the size of each struct by its name.
pub(crate) struct CWriter {
    pub(crate) prelude: String,
    sizes: BTreeMap<String, u64>,
    /// The name of each struct or union, once by its type.
    names: Map<CType, String>,
}

impl CWriter {
    pub(crate) fn new() -> Self {
        Self {
            prelude: String::new(),
            sizes: BTreeMap::new(),
            names: Map::new(),
        }
    }

    pub(crate) fn type_name(&mut self, c_type: &CType) -> String {
        match c_type {
            CType::Number { bytes, signed } => {
                format!("{}int{}_t", if *signed { "" } else { "u" }, bytes * 8)
            }
            CType::Byte => "unsigned char".to_owned(),
            CType::Float { bytes: 4 } => "float".to_owned(),
            CType::Float { .. } => "double".to_owned(),
            CType::Address => "void *".to_owned(),
            CType::Vector {
                lane_bytes, count, ..
            } => format!("V{}", u64::from(*lane_bytes) * count),
            CType::Unaligned(inner) => self.type_name(inner),
            CType::Array(..) => panic!("an array crosses only in a struct"),
            CType::Record(fields) => {
                let fields: Vec<String> = fields
                    .iter()
                    .enumerate()
                    .map(|(place, field)| self.field(field, &format!("f{place}")))
                    .collect();
                self.named(c_type, "struct", &fields)
            }
            CType::Variant { records, tag, .. } => {
                let members: Vec<String> = records
                    .iter()
                    .enumerate()
                    .map(|(place, record)| format!("{} m{place}", self.type_name(record)))
                    .collect();
                if *tag == 0 {
                    self.named(c_type, "union", &members)
                } else {
                    let tag = format!("uint{}_t tag", tag * 8);
                    let union = format!("union {{ {}; }} u", members.join("; "));
                    self.named(c_type, "struct", &[tag, union])
                }
            }
        }
    }

    fn field(&mut self, c_type: &CType, name: &str) -> String {
        match c_type {
            CType::Array(..) => {
                let mut dimensions = String::new();
                let mut element = c_type;
                while let CType::Array(inner, count) = element {
                    let _ = write!(dimensions, "[{count}]");
                    element = inner;
                }
                format!("{} {name}{dimensions}", self.type_name(element))
            }
            CType::Unaligned(inner) => {
                format!("{} __attribute__((packed))", self.field(inner, name))
            }
            CType::Number { .. }
            | CType::Byte
            | CType::Float { .. }
            | CType::Vector { .. }
            | CType::Address
            | CType::Record(_)
            | CType::Variant { .. } => format!("{} {name}", self.type_name(c_type)),
        }
    }

    /// A struct or a union of these members, defined once and asserted at
    /// the size and alignment of the language's layout.
    fn named(&mut self, c_type: &CType, keyword: &str, members: &[String]) -> String {
        if let Some(named) = self.names.get(c_type) {
            return named.clone();
        }
        let name = format!("s{}", self.sizes.len());
        let (size, align) = size_align(c_type);
        let body: String = members.iter().map(|member| format!("{member}; ")).collect();
        let _ = writeln!(
            self.prelude,
            "{keyword} {name} {{ {body}}};\n_Static_assert(sizeof({keyword} {name}) == {size} && \
             _Alignof({keyword} {name}) == {align}, \"{name}\");"
        );
        self.sizes.insert(name.clone(), size);
        let named = format!("{keyword} {name}");
        self.names.insert(c_type.clone(), named.clone());
        named
    }
}

/// The C of every prototype, `f0`, `f1`, …, each taken by its address so
/// `clang` declares it.
fn c_text(prototypes: &[Prototype], target: Target) -> (String, BTreeMap<String, u64>) {
    let mut writer = CWriter::new();
    let mut functions = String::new();
    for (place, prototype) in prototypes.iter().enumerate() {
        let result = prototype
            .result()
            .map_or_else(|| "void".to_owned(), |result| writer.type_name(result));
        let named = prototype.variadic().unwrap_or(prototype.parameters().len());
        let mut parameters: Vec<String> = prototype.parameters()[..named]
            .iter()
            .map(|parameter| writer.type_name(parameter))
            .collect();
        if prototype.variadic().is_some() {
            parameters.push("...".to_owned());
        }
        if parameters.is_empty() {
            parameters.push("void".to_owned());
        }
        let _ = writeln!(functions, "{result} f{place}({});", parameters.join(", "));
    }
    let uses: Vec<String> = (0..prototypes.len())
        .map(|place| format!("(void *)f{place}"))
        .collect();
    let text = format!(
        "{}\n{}{functions}void *uses[] = {{ {} }};\n",
        c_prelude(target),
        writer.prelude,
        uses.join(", ")
    );
    (text, writer.sizes)
}

/// The `declare` lines of LLVM text by the name of the function, each
/// read as its ABI.
fn declarations(text: &str, sizes: &BTreeMap<String, u64>) -> BTreeMap<String, String> {
    let mut types = BTreeMap::new();
    for line in text.lines() {
        if let Some((name, definition)) = line.split_once(" = type ") {
            types.insert(name.to_owned(), definition.to_owned());
        }
    }
    let mut declared = BTreeMap::new();
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("declare ") else {
            continue;
        };
        let Some((result, rest)) = rest.split_once(" @") else {
            continue;
        };
        let Some((name, rest)) = rest.split_once('(') else {
            continue;
        };
        let Some(close) = rest.rfind(')') else {
            continue;
        };
        let name = name.trim_matches('"').to_owned();
        let parameters = normal(&rest[..close], sizes);
        let result = normal(result, sizes);
        let result = match ["signext ", "zeroext "]
            .iter()
            .find_map(|attribute| Some((attribute, result.strip_prefix(attribute)?)))
        {
            Some((attribute, written)) => format!("{attribute}{}", scalars_of(written, &types)),
            None => scalars_of(&result, &types),
        };
        declared.insert(name, format!("{result} ({parameters})"));
    }
    declared
}

/// Written without the facts of values, and with each copy's type as its
/// bytes.
fn normal(written: &str, sizes: &BTreeMap<String, u64>) -> String {
    let mut out = Vec::new();
    for word in written.split(' ') {
        if matches!(
            word.trim_end_matches(','),
            "noundef" | "dead_on_unwind" | "writable" | "noalias"
        ) {
            if word.ends_with(',')
                && let Some(last) = out.last_mut()
            {
                *last = format!("{last},");
            }
            continue;
        }
        let mut word = word.to_owned();
        for copy in ["byval(", "sret("] {
            if let Some(start) = word.find(copy) {
                let inside = start + copy.len();
                if let Some(end) = word[inside..].find(')') {
                    let named = &word[inside..inside + end];
                    let key = named.rsplit('.').next().unwrap_or(named);
                    if let Some(size) = sizes.get(key) {
                        word = format!("{}[{size} x i8]{}", &word[..inside], &word[inside + end..]);
                    }
                }
            }
        }
        out.push(word);
    }
    out.join(" ")
}

/// A type of a named struct as the struct of its scalars, one alone as
/// itself; any other type as written.
fn scalars_of(written: &str, types: &BTreeMap<String, String>) -> String {
    if !written.starts_with('%') && !written.starts_with('{') {
        return written.to_owned();
    }
    let mut leaves = Vec::new();
    flatten(written, types, &mut leaves);
    match leaves.as_slice() {
        [one] => one.clone(),
        several => format!("{{ {} }}", several.join(", ")),
    }
}

fn flatten(written: &str, types: &BTreeMap<String, String>, leaves: &mut Vec<String>) {
    let written = written.trim();
    if let Some(definition) = types.get(written) {
        return flatten(definition, types, leaves);
    }
    let inner = written
        .strip_prefix("<{")
        .and_then(|rest| rest.strip_suffix("}>"))
        .or_else(|| {
            written
                .strip_prefix('{')
                .and_then(|rest| rest.strip_suffix('}'))
        });
    if let Some(inner) = inner {
        for member in split_top(inner) {
            flatten(member, types, leaves);
        }
        return;
    }
    if let Some(inner) = written
        .strip_prefix('[')
        .and_then(|rest| rest.strip_suffix(']'))
        && let Some((count, element)) = inner.split_once(" x ")
        && let Ok(count) = count.parse::<usize>()
    {
        for _ in 0..count {
            flatten(element, types, leaves);
        }
        return;
    }
    leaves.push(written.to_owned());
}

/// The members of a list of types, split at the commas outside brackets.
fn split_top(list: &str) -> Vec<&str> {
    let mut members = Vec::new();
    let (mut depth, mut start) = (0_i32, 0);
    for (at, character) in list.char_indices() {
        match character {
            '{' | '[' | '<' => depth += 1,
            '}' | ']' | '>' => depth -= 1,
            ',' if depth == 0 => {
                members.push(&list[start..at]);
                start = at + 1;
            }
            _ => {}
        }
    }
    if !list[start..].trim().is_empty() {
        members.push(&list[start..]);
    }
    members
}

/// The declarations of the prototypes, named `f0`, `f1`, …, that part
/// from `clang`'s on some target, and how many were compared; what
/// `clang` reads and writes is named by `label` in `folder`.
pub(crate) fn parted(prototypes: &[Prototype], folder: &Path, label: &str) -> (usize, Vec<String>) {
    let mut parted = Vec::new();
    let mut compared = 0;
    for target in Target::ALL {
        let (text, sizes) = c_text(prototypes, target);
        let source = folder.join(format!("{label}.{}.c", target.name()));
        let written = folder.join(format!("{label}.{}.ll", target.name()));
        std::fs::write(&source, &text).expect("the C is written");
        let ran = Command::new("clang")
            .arg(format!("--target={}", triple(target)))
            .args(["-ffreestanding", "-O0", "-S", "-emit-llvm", "-o"])
            .arg(&written)
            .arg(&source)
            .stdin(Stdio::null())
            .output()
            .expect("clang runs");
        assert!(
            ran.status.success(),
            "clang refused the C for {}:\n{}",
            target.name(),
            String::from_utf8_lossy(&ran.stderr)
        );
        let theirs = declarations(
            &std::fs::read_to_string(&written).expect("clang wrote"),
            &sizes,
        );
        let mut program = Program::new();
        for (place, prototype) in prototypes.iter().enumerate() {
            let _ = program.symbol(format!("f{place}").as_bytes(), prototype.clone());
        }
        let ours = declarations(
            &llvm_text(&program, target, luminus_backend::llvm::Facts::Written).expect("emitted"),
            &BTreeMap::new(),
        );
        let ours: BTreeMap<String, String> = ours
            .into_iter()
            .map(|(name, line)| {
                let line = normal(&line, &BTreeMap::new());
                (name, line)
            })
            .collect();
        for (place, prototype) in prototypes.iter().enumerate() {
            let name = format!("f{place}");
            let (theirs, ours) = (theirs.get(&name), ours.get(&name));
            if theirs != ours || theirs.is_none() {
                parted.push(format!(
                    "{} {name} {:?}\n  clang: {theirs:?}\n  ours:  {ours:?}",
                    target.name(),
                    prototype
                ));
            }
            compared += 1;
        }
    }
    (compared, parted)
}
