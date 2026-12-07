//! Each rule the tidy keeps, once: its name, which a mark writes, where
//! its marks may stand, whether a crate or a module may opt into it, and
//! what its count counts. What each rule keeps, and why, is at the top of
//! the module that checks it.
//!
//! Cost: none, a table; a rule is found by its name in O(the rules).

/// Where a mark stands: above an item, or at the top of a module.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Place {
    Item,
    Module,
}

impl Place {
    pub(crate) fn word(self) -> &'static str {
        match self {
            Place::Item => "item",
            Place::Module => "module",
        }
    }
}

/// What a count of a rule counts: its marks, each once, or what they
/// excuse, each thing once (as each constant under a mark of a module of
/// constants, or each item under a mark of a module that reads values as
/// they stand). A count of what is excused moves where the reach of a
/// mark does, and not where a module is split into several, each with
/// its mark.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Counted {
    Marks,
    Excused,
}

/// A rule.
pub(crate) struct Rule {
    name: &'static str,
    pub(crate) places: &'static [Place],
    /// Where a mark `tidy(scope <rule>)` may put code in the rule's scope.
    pub(crate) opt_in: Option<Place>,
    pub(crate) counted: Counted,
}

const ITEM: &[Place] = &[Place::Item];
const MODULE: &[Place] = &[Place::Module];

/// The rules, by name.
const RULES: &[Rule] = &[
    // `recursions.rs`
    Rule {
        name: "bounded",
        places: ITEM,
        opt_in: None,
        counted: Counted::Marks,
    },
    // `ends.rs`
    Rule {
        name: "ends",
        places: ITEM,
        opt_in: Some(Place::Module),
        counted: Counted::Marks,
    },
    // `questions.rs`
    Rule {
        name: "decides",
        places: ITEM,
        opt_in: Some(Place::Module),
        counted: Counted::Marks,
    },
    Rule {
        name: "waits",
        places: ITEM,
        opt_in: None,
        counted: Counted::Marks,
    },
    Rule {
        name: "forces_wait",
        places: ITEM,
        opt_in: None,
        counted: Counted::Marks,
    },
    Rule {
        name: "as_it_stands",
        places: &[Place::Item, Place::Module],
        opt_in: None,
        counted: Counted::Excused,
    },
    // `waits.rs`
    Rule {
        name: "keeps_wait",
        places: ITEM,
        opt_in: None,
        counted: Counted::Marks,
    },
    Rule {
        name: "drops_error",
        places: ITEM,
        opt_in: None,
        counted: Counted::Marks,
    },
    // `constants.rs`
    Rule {
        name: "constant",
        places: ITEM,
        opt_in: None,
        counted: Counted::Excused,
    },
    // `constructors.rs`
    Rule {
        name: "raw_constructor_number",
        places: MODULE,
        opt_in: None,
        counted: Counted::Marks,
    },
    // `source.rs`
    Rule {
        name: "reads_origin",
        places: MODULE,
        opt_in: None,
        counted: Counted::Marks,
    },
    // `roles.rs`
    Rule {
        name: "mentions_role",
        places: MODULE,
        opt_in: None,
        counted: Counted::Marks,
    },
    Rule {
        name: "token_roles",
        places: &[],
        opt_in: Some(Place::Module),
        counted: Counted::Marks,
    },
    Rule {
        name: "valid_roles",
        places: &[],
        opt_in: Some(Place::Module),
        counted: Counted::Marks,
    },
    // `drivers.rs`
    Rule {
        name: "handed_code",
        places: ITEM,
        opt_in: Some(Place::Module),
        counted: Counted::Marks,
    },
    Rule {
        name: "names_every_part",
        places: &[],
        opt_in: Some(Place::Module),
        counted: Counted::Marks,
    },
    // `costs.rs`
    Rule {
        name: "costless",
        places: MODULE,
        opt_in: None,
        counted: Counted::Marks,
    },
    // `tables.rs`
    Rule {
        name: "table",
        places: ITEM,
        opt_in: None,
        counted: Counted::Marks,
    },
    // `layers.rs`
    Rule {
        name: "layer",
        places: ITEM,
        opt_in: None,
        counted: Counted::Marks,
    },
    Rule {
        name: "mirror",
        places: ITEM,
        opt_in: None,
        counted: Counted::Marks,
    },
    // `variants.rs`
    Rule {
        name: "tests_variant",
        places: MODULE,
        opt_in: None,
        counted: Counted::Marks,
    },
    Rule {
        name: "asked_whole",
        places: ITEM,
        opt_in: None,
        counted: Counted::Marks,
    },
];

/// The rule of a name.
pub(crate) fn rule(name: &str) -> Option<&'static Rule> {
    RULES.iter().find(|rule| rule.name == name)
}
