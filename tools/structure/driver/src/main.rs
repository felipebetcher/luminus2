//! The compiler's own account of every item of a crate and of every name
//! its code writes: the facts `tools/structure` measures, beside
//! rust-analyzer's index, which it checks them against.
//!
//! Cargo runs it in place of `rustc` (`RUSTC_WORKSPACE_WRAPPER`) for the
//! crates of the workspace. It compiles as `rustc` does and, where the
//! analysis ends, writes one file of facts for the target into the folder
//! `STRUCTURE_FACTS` names, then lets the compilation go on.
//!
//! An item is known by its key, where its name is written:
//! `file:line:column`, the line from 1 and the column in bytes from 0. It
//! is where rust-analyzer's index puts the item's definition, so the two
//! sources join on it with no path to compare. An item a macro's body
//! writes is made anew by each call: its key adds `@` and the place of
//! the call. An owner is the item whose
//! code holds a name: a field or a variant is its type's, an item nested in
//! a body is the outermost body's, and what an `impl` header or a `use`
//! writes is its module's, `mod:<path>`. A target outside the workspace
//! has the key `-`. Code a derive, an attribute macro or the test harness
//! generates is left out: the program did not write it.
//!
//! One fact a line, its fields split by tabs, in this order:
//!
//! - `target`: the crate, `lib`, `bin` or `test` (a harness build), and
//!   its root file.
//! - `def`: an item: its key, kind, parent's key (an item of an impl has
//!   the impl, `impl@<place>`), module, declared visibility (`pub`,
//!   `pub(crate)`, `pub(in <module>)` or `private`), whether another crate
//!   can name it through any chain of re-exports (1 or 0, the compiler's
//!   effective visibility), and path.
//! - `name`: an owner names an item, as the compiler resolved it: each
//!   segment of a path (`how` is `use` in a `use`), the method of a call
//!   (`method`), the field of an access, a literal or a pattern (`field`),
//!   a macro called (`macro`, once for each place it is called). Fields:
//!   owner, crate and key of the item, its kind, the first place, how many
//!   places, how many of them a macro wrote, and `how`. Where a macro wrote
//!   a name, the place is where the macro was called.
//! - `impl`: an impl, the crate and key of its self type, and those of its
//!   trait, `-` where there is none.
//! - `implements`: an item of a trait impl, and the crate and key of the
//!   item of the trait it implements.
//! - `reexport`: a module, the name it re-exports, the visibility (`pub`
//!   or `restricted`), and the crate, key and kind of the item.
//! - `use`: what the MIR of an owner's bodies uses, written or not: the
//!   functions it calls or takes as values (`function`), the method of an
//!   impl a call through a trait reaches (`impl_function`), the types of
//!   its places (`type`), the fields and variants it projects or builds.
//!   Fields: owner, crate, key, kind, `how`.
//! - `write`: an owner's MIR writes a field: assigns it (`set`) or takes
//!   it by `&mut` or `&raw mut` (`lend`), as the last field of the place
//!   written; `set_within` and `lend_within` where a field further in is
//!   written in place (`a` of `a.b = x` when `a` is held by value or in a
//!   `Box`; not when it is a reference). Fields: owner, crate, key, `how`,
//!   the first place, and how many MIR statements do it.
//! - `deref`: a type that dereferences (`Deref`) to another: the crate and
//!   key of each. A target that is a parameter of the type is the
//!   parameter's default. `deref_mut`: a type that implements `DerefMut`.
//!
//! Cost: one walk of the HIR and one of the MIR of each body, linear in
//! the size of the crate. The MIR is built with no optimization
//! (`-Zmir-opt-level=0`), so no call is inlined away.

#![feature(rustc_private)]

extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
extern crate rustc_structures;

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::path::PathBuf;

use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::def_id::{DefId, LOCAL_CRATE, LocalDefId};
use rustc_hir::intravisit::{self, Visitor};
use rustc_middle::hir::nested_filter;
use rustc_middle::mir;
use rustc_middle::mir::visit::Visitor as _;
use rustc_middle::ty::{self, TyCtxt};
use rustc_span::hygiene::{ExpnKind, MacroKind};
use rustc_span::{FileName, Span};

fn main() -> std::process::ExitCode {
    let arguments: Vec<String> = std::env::args().collect();
    // Cargo calls `driver rustc <arguments>`: the second is the compiler
    // it would have run, which this one stands for.
    let mut compiler_arguments = vec![arguments[0].clone()];
    compiler_arguments.extend(arguments.iter().skip(2).cloned());
    let folder = std::env::var_os("STRUCTURE_FACTS").map(PathBuf::from);
    let compiles_a_crate = arguments.iter().any(|argument| argument == "--crate-name");
    match folder {
        Some(folder) if compiles_a_crate => {
            compiler_arguments.push("-Zmir-opt-level=0".into());
            compiler_arguments.push("-Zinline-mir=no".into());
            let mut callbacks = Callbacks { folder };
            rustc_driver::catch_with_exit_code(|| {
                rustc_driver::compiler_entrypoint(&compiler_arguments, &mut callbacks)
            })
        }
        _ => {
            let mut callbacks = Plain;
            rustc_driver::catch_with_exit_code(|| {
                rustc_driver::compiler_entrypoint(&compiler_arguments, &mut callbacks)
            })
        }
    }
}

struct Plain;

impl rustc_driver::Callbacks for Plain {}

struct Callbacks {
    folder: PathBuf,
}

impl rustc_driver::Callbacks for Callbacks {
    fn after_analysis(
        &mut self,
        _compiler: &rustc_interface::interface::Compiler,
        tcx: TyCtxt<'_>,
    ) -> rustc_driver::Compilation {
        let mut facts = Facts {
            tcx,
            out: String::new(),
            typeck: None,
            in_use: false,
            calls: HashSet::new(),
            names: HashMap::new(),
            uses: HashSet::new(),
            writes: HashMap::new(),
        };
        facts.collect();
        let crate_name = tcx.crate_name(LOCAL_CRATE);
        let role = role(tcx);
        let identity = tcx.stable_crate_id(LOCAL_CRATE).as_u64();
        let path = self
            .folder
            .join(format!("{crate_name}.{role}.{identity:016x}.tsv"));
        std::fs::write(&path, facts.out).expect("the facts are written");
        rustc_driver::Compilation::Continue
    }
}

/// What the target compiled is: a `lib`, a `bin`, or a `test` harness.
fn role(tcx: TyCtxt<'_>) -> &'static str {
    if tcx.sess.opts.test {
        "test"
    } else if tcx
        .crate_types()
        .contains(&rustc_structures::CrateType::Executable)
    {
        "bin"
    } else {
        "lib"
    }
}

/// Where a name is written: how many times in its owner, how many of
/// those by a macro, and the first place.
struct Sites {
    count: u32,
    by_macro: u32,
    first: String,
}

struct Facts<'tcx> {
    tcx: TyCtxt<'tcx>,
    out: String,
    typeck: Option<&'tcx ty::TypeckResults<'tcx>>,
    in_use: bool,
    calls: HashSet<(LocalDefId, rustc_span::BytePos, DefId)>,
    names: HashMap<(String, String, String, &'static str, &'static str), Sites>,
    uses: HashSet<(String, String, &'static str)>,
    writes: HashMap<(String, String, String, &'static str), Sites>,
}

/// The kinds of definition that are items of the fact base.
fn is_item(kind: DefKind) -> bool {
    matches!(
        kind,
        DefKind::Mod
            | DefKind::Struct
            | DefKind::Union
            | DefKind::Enum
            | DefKind::Variant
            | DefKind::Trait
            | DefKind::TyAlias
            | DefKind::ForeignTy
            | DefKind::TraitAlias
            | DefKind::AssocTy
            | DefKind::Fn
            | DefKind::Const
            | DefKind::Static { .. }
            | DefKind::AssocFn
            | DefKind::AssocConst
            | DefKind::Macro(_)
            | DefKind::Field
    )
}

/// The kinds whose code is a body: an item nested in one is part of it.
fn has_body(kind: DefKind) -> bool {
    matches!(
        kind,
        DefKind::Fn
            | DefKind::AssocFn
            | DefKind::Const
            | DefKind::Static { .. }
            | DefKind::AssocConst
            | DefKind::Closure
            | DefKind::AnonConst
    )
}

/// The kind of a definition, where an associated item says whether it
/// is a trait's, an inherent impl's or a trait impl's.
fn kind_of(tcx: TyCtxt<'_>, def: DefId) -> &'static str {
    let kind = tcx.def_kind(def);
    if matches!(
        kind,
        DefKind::AssocFn | DefKind::AssocTy | DefKind::AssocConst
    ) {
        let in_trait_impl = tcx.trait_impl_of_assoc(def).is_some();
        let in_trait = tcx.trait_of_assoc(def).is_some();
        return match (kind, in_trait, in_trait_impl) {
            (DefKind::AssocFn, true, _) => "trait_method",
            (DefKind::AssocFn, _, true) => "impl_method",
            (DefKind::AssocTy, true, _) => "trait_assoc_type",
            (DefKind::AssocTy, _, true) => "impl_assoc_type",
            (DefKind::AssocConst, true, _) => "trait_assoc_constant",
            (DefKind::AssocConst, _, true) => "impl_assoc_constant",
            _ => kind_name(kind),
        };
    }
    kind_name(kind)
}

fn kind_name(kind: DefKind) -> &'static str {
    match kind {
        DefKind::Mod => "module",
        DefKind::Struct => "struct",
        DefKind::Union => "union",
        DefKind::Enum => "enum",
        DefKind::Variant => "variant",
        DefKind::Trait => "trait",
        DefKind::TyAlias => "type_alias",
        DefKind::ForeignTy => "foreign_type",
        DefKind::TraitAlias => "trait_alias",
        DefKind::AssocTy => "assoc_type",
        DefKind::Fn => "function",
        DefKind::Const => "constant",
        DefKind::Static { .. } => "static",
        DefKind::AssocFn => "method",
        DefKind::AssocConst => "assoc_constant",
        DefKind::Macro(_) => "macro",
        DefKind::Field => "field",
        DefKind::Ctor(..) => "constructor",
        DefKind::Impl { .. } => "impl",
        _ => "other",
    }
}

impl<'tcx> Facts<'tcx> {
    fn collect(&mut self) {
        let tcx = self.tcx;
        let crate_name = tcx.crate_name(LOCAL_CRATE);
        let root = tcx
            .sess
            .io
            .input
            .opt_path()
            .and_then(|path| path.to_str())
            .unwrap_or("-")
            .to_owned();
        writeln!(self.out, "target\t{crate_name}\t{}\t{root}", role(tcx)).unwrap();
        let exported = tcx.effective_visibilities(());
        for local in tcx.iter_local_def_id() {
            let kind = tcx.def_kind(local);
            if matches!(kind, DefKind::Impl { .. }) && !self.generated(local) {
                self.impl_of(local);
                self.deref_of(local);
            }
            if !is_item(kind) || self.generated(local) {
                continue;
            }
            let Some(key) = self.key(local.to_def_id()) else {
                continue;
            };
            let parent = self.parent_key(local);
            let module = self.module_path(local);
            let visibility = self.visibility(local);
            let is_exported = u8::from(exported.is_exported(local));
            let path = tcx.def_path_str(local.to_def_id());
            writeln!(
                self.out,
                "def\t{key}\t{}\t{parent}\t{module}\t{visibility}\t{is_exported}\t{path}",
                kind_of(tcx, local.to_def_id())
            )
            .unwrap();
            if matches!(
                kind,
                DefKind::AssocFn | DefKind::AssocTy | DefKind::AssocConst
            ) && let Some(implemented) = tcx.associated_item(local).trait_item_def_id()
            {
                let (crate_name, trait_key, _) = self.target(implemented);
                writeln!(self.out, "implements\t{key}\t{crate_name}\t{trait_key}").unwrap();
            }
        }
        self.reexports();
        tcx.hir_visit_all_item_likes_in_crate(self);
        self.write_names();
        for owner in tcx.hir_body_owners() {
            self.body(owner);
        }
        self.write_writes();
    }

    /// Where a span starts, as `file:line:column`, for a file of the
    /// workspace, whose name cargo gives relative to it.
    fn location(&self, span: Span) -> Option<String> {
        let source_map = self.tcx.sess.source_map();
        let low = span.lo();
        let file = source_map.lookup_source_file(low);
        let name = match &file.name {
            FileName::Real(real) => real.local_path()?.to_str()?.to_owned(),
            _ => return None,
        };
        if name.starts_with('/') {
            return None;
        }
        let line = file.lookup_line(file.relative_position(low))?;
        let begin = file.line_begin_pos(low);
        Some(format!("{name}:{}:{}", line + 1, (low - begin).0))
    }

    /// Whether a definition is code the compiler wrote and the program
    /// did not: a derive's impl, what an attribute macro adds (the
    /// descriptor of a `#[test]`), the harness of a test build.
    fn generated(&self, local: LocalDefId) -> bool {
        let span = self.tcx.def_span(local);
        span.from_expansion()
            && matches!(
                span.ctxt().outer_expn_data().kind,
                ExpnKind::Macro(MacroKind::Derive | MacroKind::Attr, _) | ExpnKind::AstPass(_)
            )
    }

    /// The fact `impl`: the type an impl is of, and the trait it
    /// implements.
    fn impl_of(&mut self, local: LocalDefId) {
        let tcx = self.tcx;
        let Some(location) = self.identity(tcx.def_span(local)) else {
            return;
        };
        let self_type = tcx
            .type_of(local)
            .instantiate_identity()
            .skip_normalization();
        let (type_crate, type_key) = match self_type.peel_refs().kind() {
            ty::Adt(adt, _) => {
                let (crate_name, key, _) = self.target(adt.did());
                (crate_name, key)
            }
            _ => ("-".to_owned(), "-".to_owned()),
        };
        let (trait_crate, trait_key) = match tcx.impl_opt_trait_id(local.to_def_id()) {
            Some(trait_def) => {
                let (crate_name, key, _) = self.target(trait_def);
                (crate_name, key)
            }
            None => ("-".to_owned(), "-".to_owned()),
        };
        writeln!(
            self.out,
            "impl\timpl@{location}\t{type_crate}\t{type_key}\t{trait_crate}\t{trait_key}"
        )
        .unwrap();
    }

    /// The fact `deref`, for an impl of `Deref`.
    fn deref_of(&mut self, local: LocalDefId) {
        let tcx = self.tcx;
        let lang = tcx.lang_items();
        let Some(trait_def) = tcx.impl_opt_trait_id(local.to_def_id()) else {
            return;
        };
        let self_type = tcx
            .type_of(local)
            .instantiate_identity()
            .skip_normalization();
        let ty::Adt(adt, arguments) = self_type.kind() else {
            return;
        };
        if Some(trait_def) == lang.deref_mut_trait() {
            let (self_crate, self_key, _) = self.target(adt.did());
            writeln!(self.out, "deref_mut\t{self_crate}\t{self_key}").unwrap();
            return;
        }
        if Some(trait_def) != lang.deref_trait() {
            return;
        }
        let Some(target_item) = tcx
            .associated_item_def_ids(local)
            .iter()
            .find(|item| tcx.associated_item(**item).trait_item_def_id() == lang.deref_target())
        else {
            return;
        };
        let mut target = tcx
            .type_of(*target_item)
            .instantiate_identity()
            .skip_normalization();
        if let ty::Param(_) = target.kind() {
            // A target the impl leaves open is the type's own parameter:
            // read its default where the type gives one.
            let position = arguments
                .iter()
                .position(|argument| argument.as_type() == Some(target));
            let generics = tcx.generics_of(adt.did());
            let default = position
                .and_then(|index| u32::try_from(index).ok())
                .map(|index| generics.param_at(index as usize, tcx))
                .and_then(|parameter| parameter.default_value(tcx))
                .and_then(|value| value.instantiate_identity().skip_normalization().as_type());
            match default {
                Some(default) => target = default,
                None => return,
            }
        }
        let ty::Adt(target_adt, _) = target.kind() else {
            return;
        };
        let (self_crate, self_key, _) = self.target(adt.did());
        let (target_crate, target_key, _) = self.target(target_adt.did());
        writeln!(
            self.out,
            "deref\t{self_crate}\t{self_key}\t{target_crate}\t{target_key}"
        )
        .unwrap();
    }

    /// Where a definition is written, as its identity: where a macro's
    /// body wrote it, the place in the macro and, after `@`, the place
    /// the macro was called, since each call makes the item anew.
    fn identity(&self, span: Span) -> Option<String> {
        let place = self.location(span)?;
        if span.from_expansion()
            && let Some(call) = self.location(span.source_callsite())
            && call != place
        {
            return Some(format!("{place}@{call}"));
        }
        Some(place)
    }

    /// The key of a definition: where its name is written.
    fn key(&self, def: DefId) -> Option<String> {
        let tcx = self.tcx;
        let def = match tcx.def_kind(def) {
            DefKind::Ctor(..) => tcx.parent(def),
            _ => def,
        };
        let span = tcx.def_ident_span(def)?;
        self.identity(span)
    }

    fn parent_key(&self, local: LocalDefId) -> String {
        let tcx = self.tcx;
        let mut current = local;
        while let Some(parent) = tcx.opt_local_parent(current) {
            let kind = tcx.def_kind(parent);
            if matches!(kind, DefKind::Impl { .. })
                && let Some(location) = self.identity(tcx.def_span(parent))
            {
                return format!("impl@{location}");
            }
            if is_item(kind)
                && let Some(key) = self.key(parent.to_def_id())
            {
                return key;
            }
            current = parent;
        }
        "-".into()
    }

    fn module_key(&self, local: LocalDefId) -> String {
        format!("mod:{}", self.module_path(local))
    }

    /// The path of the module an item is written in, from the crate root.
    fn module_path(&self, local: LocalDefId) -> String {
        let module = self.tcx.parent_module_from_def_id(local).to_local_def_id();
        self.path_of_module(module)
    }

    fn path_of_module(&self, module: LocalDefId) -> String {
        let path = self.tcx.def_path(module.to_def_id());
        let names: Vec<String> = path
            .data
            .iter()
            .map(|segment| segment.data.to_string())
            .collect();
        names.join("::")
    }

    /// The visibility an item is declared with: `pub`, `pub(crate)`,
    /// `private` (its module) or `pub(in <module>)`.
    fn visibility(&self, local: LocalDefId) -> String {
        let tcx = self.tcx;
        match tcx.visibility(local.to_def_id()) {
            ty::Visibility::Public => "pub".into(),
            ty::Visibility::Restricted(module) => {
                let module = module.expect_local().to_local_def_id();
                if module == tcx.parent_module_from_def_id(local).to_local_def_id() {
                    "private".into()
                } else if module == rustc_hir::def_id::CRATE_DEF_ID {
                    "pub(crate)".into()
                } else {
                    format!("pub(in {})", self.path_of_module(module))
                }
            }
        }
    }

    /// The facts `reexport`: the names each module re-exports.
    fn reexports(&mut self) {
        let tcx = self.tcx;
        let mut modules = vec![rustc_hir::def_id::CRATE_DEF_ID];
        modules.extend(
            tcx.iter_local_def_id()
                .filter(|local| tcx.def_kind(*local) == DefKind::Mod),
        );
        for module in modules {
            let path = self.path_of_module(module);
            for child in tcx.module_children_local(module) {
                if child.reexport_chain.is_empty() {
                    continue;
                }
                let Res::Def(_, def) = child.res else {
                    continue;
                };
                let visibility = match child.vis {
                    ty::Visibility::Public => "pub".to_owned(),
                    ty::Visibility::Restricted(_) => "restricted".to_owned(),
                };
                let (crate_name, key, kind) = self.target(def);
                writeln!(
                    self.out,
                    "reexport\t{path}\t{}\t{visibility}\t{crate_name}\t{key}\t{kind}",
                    child.ident
                )
                .unwrap();
            }
        }
    }

    /// The item whose code holds what an owner holds: a field or a variant
    /// is its type's, an item nested in a body is the outermost body's,
    /// and an `impl` header or a `use` is its module's.
    fn owner_key(&self, local: LocalDefId) -> String {
        let tcx = self.tcx;
        let local = tcx.typeck_root_def_id(local.to_def_id()).expect_local();
        let mut chosen = local;
        let mut current = local;
        while let Some(parent) = tcx.opt_local_parent(current) {
            let kind = tcx.def_kind(parent);
            if matches!(kind, DefKind::Mod) {
                break;
            }
            if has_body(kind) {
                chosen = parent;
            }
            current = parent;
        }
        loop {
            match tcx.def_kind(chosen) {
                DefKind::Field | DefKind::Variant | DefKind::Ctor(..) => {
                    chosen = tcx.local_parent(chosen);
                }
                kind if is_item(kind) => {
                    return self
                        .key(chosen.to_def_id())
                        .unwrap_or_else(|| self.module_key(chosen));
                }
                _ => return self.module_key(chosen),
            }
        }
    }

    fn target(&self, def: DefId) -> (String, String, &'static str) {
        let tcx = self.tcx;
        let def = match tcx.def_kind(def) {
            DefKind::Ctor(..) => tcx.parent(def),
            _ => def,
        };
        let crate_name = tcx.crate_name(def.krate).to_string();
        let key = if is_item(tcx.def_kind(def)) {
            self.key(def)
        } else {
            None
        };
        (
            crate_name,
            key.unwrap_or_else(|| "-".into()),
            kind_of(tcx, def),
        )
    }

    fn name(&mut self, owner_local: LocalDefId, def: DefId, span: Span, how: &'static str) {
        if self.generated(owner_local) {
            return;
        }
        let owner = self.owner_key(owner_local);
        let (crate_name, key, kind) = self.target(def);
        let site = self
            .location(span.source_callsite())
            .unwrap_or_else(|| "-".into());
        let entry = self
            .names
            .entry((owner, crate_name, key, kind, how))
            .or_insert_with(|| Sites {
                count: 0,
                by_macro: 0,
                first: site,
            });
        entry.count += 1;
        entry.by_macro += u32::from(span.from_expansion());
        self.macros(owner_local, span);
    }

    /// The macros whose expansion wrote a span, each counted once for each
    /// place it is called: a macro is named where it is called, and the
    /// compiler sees only what it expanded to.
    fn macros(&mut self, owner: LocalDefId, span: Span) {
        let mut context = span.ctxt();
        while !context.is_root() {
            let data = context.outer_expn_data();
            if let (ExpnKind::Macro(MacroKind::Bang, _), Some(macro_def)) =
                (data.kind, data.macro_def_id)
            {
                let call = data.call_site;
                if self.calls.insert((owner, call.lo(), macro_def)) {
                    self.name(owner, macro_def, call, "macro");
                }
            }
            context = data.call_site.ctxt();
        }
    }

    fn write_names(&mut self) {
        let mut names: Vec<_> = std::mem::take(&mut self.names).into_iter().collect();
        names.sort_by(|a, b| a.0.cmp(&b.0));
        for ((owner, crate_name, key, kind, how), sites) in names {
            writeln!(
                self.out,
                "name\t{owner}\t{crate_name}\t{key}\t{kind}\t{}\t{}\t{}\t{how}",
                sites.first, sites.count, sites.by_macro
            )
            .unwrap();
        }
    }

    fn write_writes(&mut self) {
        let mut writes: Vec<_> = std::mem::take(&mut self.writes).into_iter().collect();
        writes.sort_by(|a, b| a.0.cmp(&b.0));
        for ((owner, crate_name, key, how), sites) in writes {
            writeln!(
                self.out,
                "write\t{owner}\t{crate_name}\t{key}\t{how}\t{}\t{}",
                sites.first, sites.count
            )
            .unwrap();
        }
    }

    fn uses(&mut self, owner: &str, def: DefId, how: &'static str) {
        let (crate_name, key, kind) = self.target(def);
        if !self
            .uses
            .insert((owner.to_owned(), format!("{crate_name}\t{key}"), how))
        {
            return;
        }
        writeln!(self.out, "use\t{owner}\t{crate_name}\t{key}\t{kind}\t{how}").unwrap();
    }

    fn body(&mut self, owner: LocalDefId) {
        let tcx = self.tcx;
        if self.generated(tcx.typeck_root_def_id(owner.to_def_id()).expect_local()) {
            return;
        }
        let body = match tcx.def_kind(owner) {
            DefKind::Fn | DefKind::AssocFn | DefKind::Closure => tcx.optimized_mir(owner),
            DefKind::Const | DefKind::Static { .. } | DefKind::AssocConst | DefKind::AnonConst => {
                if tcx.generics_of(owner).count() > 0
                    && !matches!(tcx.def_kind(owner), DefKind::Static { .. })
                {
                    return;
                }
                tcx.mir_for_ctfe(owner)
            }
            _ => return,
        };
        let owner_key = self.owner_key(owner);
        let mut walk = BodyUses {
            facts: self,
            body,
            owner: owner_key,
        };
        walk.visit_body(body);
    }
}

struct BodyUses<'a, 'tcx> {
    facts: &'a mut Facts<'tcx>,
    body: &'tcx mir::Body<'tcx>,
    owner: String,
}

impl<'tcx> BodyUses<'_, 'tcx> {
    fn types(&mut self, ty: ty::Ty<'tcx>) {
        for argument in ty.walk() {
            let Some(inner) = argument.as_type() else {
                continue;
            };
            match inner.kind() {
                ty::Adt(adt, _) => self.facts.uses(&self.owner.clone(), adt.did(), "type"),
                ty::Dynamic(predicates, ..) => {
                    if let Some(principal) = predicates.principal_def_id() {
                        self.facts.uses(&self.owner.clone(), principal, "type");
                    }
                }
                _ => {}
            }
        }
    }
}

impl<'tcx> BodyUses<'_, 'tcx> {
    /// The fields a place written writes: the last field projected, and
    /// those further in that hold it by value or in a `Box`.
    fn writes(
        &mut self,
        place: &mir::Place<'tcx>,
        mutation: mir::visit::MutatingUseContext,
        location: mir::Location,
    ) {
        use mir::visit::MutatingUseContext as Mutation;
        let tcx = self.facts.tcx;
        let (direct, within) = match mutation {
            Mutation::Store
            | Mutation::SetDiscriminant
            | Mutation::AsmOutput
            | Mutation::Call
            | Mutation::Yield => ("set", "set_within"),
            Mutation::Borrow | Mutation::RawBorrow => ("lend", "lend_within"),
            Mutation::Drop | Mutation::Projection => return,
        };
        let projections: Vec<_> = place.as_ref().iter_projections().collect();
        let mut first = true;
        for (base, element) in projections.into_iter().rev() {
            match element {
                mir::ProjectionElem::Deref => {
                    // Past a reference, what holds it is not changed.
                    if !base.ty(self.body, tcx).ty.is_box() {
                        return;
                    }
                }
                mir::ProjectionElem::Field(field, _) => {
                    let place_ty = base.ty(self.body, tcx);
                    let ty::Adt(adt, _) = place_ty.ty.kind() else {
                        // A closure's captures or a tuple: no field of an
                        // item, but what holds them is written in place.
                        first = false;
                        continue;
                    };
                    let variant = match place_ty.variant_index {
                        Some(index) => adt.variant(index),
                        None if !adt.is_enum() => adt.non_enum_variant(),
                        None => return,
                    };
                    let how = if first { direct } else { within };
                    first = false;
                    let span = self.body.source_info(location).span.source_callsite();
                    let Some(site) = self.facts.location(span) else {
                        continue;
                    };
                    let (crate_name, key, _) = self.facts.target(variant.fields[field].did);
                    let entry = self
                        .facts
                        .writes
                        .entry((self.owner.clone(), crate_name, key, how))
                        .or_insert_with(|| Sites {
                            first: site,
                            count: 0,
                            by_macro: 0,
                        });
                    entry.count += 1;
                }
                _ => {}
            }
        }
    }
}

impl<'tcx> mir::visit::Visitor<'tcx> for BodyUses<'_, 'tcx> {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>, _: mir::visit::TyContext) {
        self.types(ty);
    }

    fn visit_const_operand(&mut self, constant: &mir::ConstOperand<'tcx>, location: mir::Location) {
        let tcx = self.facts.tcx;
        let ty = constant.const_.ty();
        if let ty::FnDef(def, arguments) = *ty.kind() {
            let owner = self.owner.clone();
            self.facts.uses(&owner, def, "function");
            let environment = self.body.typing_env(tcx);
            let resolved = arguments
                .no_bound_vars()
                .and_then(|arguments| {
                    ty::Instance::try_resolve(tcx, environment, def, arguments).ok()
                })
                .flatten();
            if let Some(instance) = resolved {
                let reached = instance.def_id();
                if reached != def && matches!(instance.def, ty::InstanceKind::Item(_)) {
                    self.facts.uses(&owner, reached, "impl_function");
                }
            }
        }
        self.types(ty);
        self.super_const_operand(constant, location);
    }

    fn visit_place(
        &mut self,
        place: &mir::Place<'tcx>,
        context: mir::visit::PlaceContext,
        location: mir::Location,
    ) {
        let tcx = self.facts.tcx;
        if let mir::visit::PlaceContext::MutatingUse(mutation) = context {
            self.writes(place, mutation, location);
        }
        for (base, element) in place.as_ref().iter_projections() {
            match element {
                mir::ProjectionElem::Field(field, _) => {
                    let place_ty = base.ty(self.body, tcx);
                    if let ty::Adt(adt, _) = place_ty.ty.kind() {
                        let variant = match place_ty.variant_index {
                            Some(index) => adt.variant(index),
                            None if !adt.is_enum() => adt.non_enum_variant(),
                            None => continue,
                        };
                        let owner = self.owner.clone();
                        self.facts.uses(&owner, variant.fields[field].did, "field");
                    }
                }
                mir::ProjectionElem::Downcast(_, index) => {
                    let place_ty = base.ty(self.body, tcx);
                    if let ty::Adt(adt, _) = place_ty.ty.kind() {
                        let owner = self.owner.clone();
                        self.facts
                            .uses(&owner, adt.variant(index).def_id, "variant");
                    }
                }
                _ => {}
            }
        }
        self.super_place(place, context, location);
    }

    fn visit_rvalue(&mut self, rvalue: &mir::Rvalue<'tcx>, location: mir::Location) {
        if let mir::Rvalue::Aggregate(kind, _) = rvalue
            && let mir::AggregateKind::Adt(def, index, ..) = **kind
        {
            let adt = self.facts.tcx.adt_def(def);
            let variant = adt.variant(index);
            let owner = self.owner.clone();
            if adt.is_enum() {
                self.facts.uses(&owner, variant.def_id, "variant");
            }
            for field in &variant.fields {
                self.facts.uses(&owner, field.did, "field");
            }
        }
        self.super_rvalue(rvalue, location);
    }
}

impl<'tcx> Visitor<'tcx> for Facts<'tcx> {
    type NestedFilter = nested_filter::All;

    fn maybe_tcx(&mut self) -> Self::MaybeTyCtxt {
        self.tcx
    }

    fn visit_nested_body(&mut self, body_id: hir::BodyId) {
        let previous = self.typeck.replace(self.tcx.typeck_body(body_id));
        let body = self.tcx.hir_body(body_id);
        self.visit_body(body);
        self.typeck = previous;
    }

    fn visit_path(&mut self, path: &hir::Path<'tcx>, hir_id: hir::HirId) {
        let how = if self.in_use { "use" } else { "path" };
        for segment in path.segments {
            if let Res::Def(_, def) = segment.res {
                self.name(hir_id.owner.def_id, def, segment.ident.span, how);
            }
        }
        if let Res::Def(_, def) = path.res
            && path
                .segments
                .last()
                .is_none_or(|segment| segment.res != path.res)
        {
            self.name(hir_id.owner.def_id, def, path.span, how);
        }
        intravisit::walk_path(self, path);
    }

    fn visit_use(&mut self, tree: &'tcx hir::UseTree<'tcx>, hir_id: hir::HirId, _: LocalDefId) {
        let outer = std::mem::replace(&mut self.in_use, true);
        intravisit::walk_use(self, tree, hir_id);
        self.in_use = outer;
    }

    fn visit_qpath(&mut self, qpath: &'tcx hir::QPath<'tcx>, id: hir::HirId, _span: Span) {
        if let hir::QPath::TypeRelative(_, segment) = qpath
            && let Some((_, def)) = self.typeck.and_then(|typeck| typeck.type_dependent_def(id))
        {
            self.name(id.owner.def_id, def, segment.ident.span, "path");
        }
        intravisit::walk_qpath(self, qpath, id);
    }

    fn visit_expr(&mut self, expr: &'tcx hir::Expr<'tcx>) {
        if let Some(typeck) = self.typeck {
            let owner = expr.hir_id.owner.def_id;
            match expr.kind {
                hir::ExprKind::MethodCall(segment, ..) => {
                    if let Some(def) = typeck.type_dependent_def_id(expr.hir_id) {
                        self.name(owner, def, segment.ident.span, "method");
                    }
                }
                hir::ExprKind::Field(base, ident) => {
                    if let Some(index) = typeck.opt_field_index(expr.hir_id) {
                        let base_ty = typeck.expr_ty_adjusted(base).peel_refs();
                        if let ty::Adt(adt, _) = base_ty.kind()
                            && !adt.is_enum()
                        {
                            let field = adt.non_enum_variant().fields[index].did;
                            self.name(owner, field, ident.span, "field");
                        }
                    }
                }
                hir::ExprKind::Struct(qpath, fields, _) => {
                    let res = typeck.qpath_res(qpath, expr.hir_id);
                    if let ty::Adt(adt, _) = typeck.expr_ty(expr).kind() {
                        let variant = adt.variant_of_res(res);
                        for field in fields {
                            if let Some(index) = typeck.opt_field_index(field.hir_id) {
                                self.name(
                                    owner,
                                    variant.fields[index].did,
                                    field.ident.span,
                                    "field",
                                );
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        intravisit::walk_expr(self, expr);
    }

    fn visit_pat(&mut self, pat: &'tcx hir::Pat<'tcx>) {
        if let (Some(typeck), hir::PatKind::Struct(qpath, fields, _)) = (self.typeck, &pat.kind) {
            let res = typeck.qpath_res(qpath, pat.hir_id);
            if let ty::Adt(adt, _) = typeck.pat_ty(pat).kind() {
                let variant = adt.variant_of_res(res);
                for field in *fields {
                    if let Some(index) = typeck.opt_field_index(field.hir_id) {
                        self.name(
                            pat.hir_id.owner.def_id,
                            variant.fields[index].did,
                            field.ident.span,
                            "field",
                        );
                    }
                }
            }
        }
        intravisit::walk_pat(self, pat);
    }
}
