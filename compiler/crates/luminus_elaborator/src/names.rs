//! What a block gives the blocks after it, and the names of a file.

use std::collections::HashMap;
use std::ops::Range;
use std::sync::Arc;

use luminus_diagnostics::Diagnostic;
use luminus_kernel::{Part, Rule, Rules};
use luminus_structures::WordBuildHasher;
use luminus_syntax::{Node, Statement, Token};
use luminus_terms::{Block, Member};

/// A token or a node of a statement.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum At {
    Token(Token),
    Node(Node),
}

/// A place in a file that does not move when the text before its
/// statement changes: a statement by its number, and a token or a node
/// counted from its start.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Place {
    pub statement: u32,
    pub at: At,
}

impl Place {
    /// The bytes of the place, given its statement.
    #[must_use]
    pub fn bytes(self, statement: Statement<'_>) -> Range<u32> {
        match self.at {
            At::Token(token) => statement.token_bytes(token),
            At::Node(node) => statement.node_bytes(node),
        }
    }
}

/// A constructor of a `type`, by its name; none for the one with no name.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Constructor {
    pub name: Option<String>,
    pub member: Member,
}

/// A name a block gives the file.
#[derive(Clone, Debug)]
pub struct Export {
    pub name: String,
    /// The statement that brings the name into scope: it is seen from the
    /// statement after.
    pub statement: u32,
    /// The member the name stands for; none where its definition failed
    /// and left no type.
    pub member: Option<Member>,
    /// The constructors, where the name is a `type`.
    pub constructors: Vec<Constructor>,
}

/// A definition that could not be checked, and the first name it
/// mentions that has no type.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotChecked {
    pub name: String,
    pub mentions: String,
    pub statement: u32,
}

/// A part of a member of another block that the rules read.
#[derive(Clone, Debug)]
pub struct ReadOf {
    pub block: Arc<Block>,
    pub member: Member,
    pub part: Part,
}

/// What elaborating a block gives.
pub struct Elaborated {
    /// The block proposed; none where no member has a type.
    pub block: Option<Arc<Block>>,
    /// Whether every statement was elaborated, so that the kernel is
    /// asked. A block that is not whole still gives its names, with the
    /// types they kept, to what mentions them.
    pub whole: bool,
    pub exports: Vec<Export>,
    /// The place of each member of the block, for what the kernel says of
    /// it.
    pub places: Vec<Place>,
    pub diagnostics: Vec<Diagnostic<Place>>,
    pub not_checked: Vec<NotChecked>,
    /// What the rules read of other blocks, each part once, in the order
    /// first read.
    pub reads: Vec<ReadOf>,
    /// The rules of computation its lemmas state, each asked what
    /// LUS2051 asks: they are in force in the blocks after this one.
    pub rules: Vec<Arc<Rule>>,
}

pub(crate) struct Named {
    pub(crate) statement: u32,
    /// None where the definition failed and left no type.
    pub(crate) member: Option<(Arc<Block>, Member)>,
}

/// The names of a file that the blocks elaborated so far give. A lookup
/// and an addition are O(1) expected.
#[derive(Default)]
pub struct Names {
    pub(crate) entries: HashMap<String, Named>,
    /// The constructors of each `type`, by the address of its block and
    /// its member.
    pub(crate) types: HashMap<(usize, Member), Vec<Constructor>, WordBuildHasher>,
    /// The rules of computation in force after the blocks added: those
    /// of the lemmas of each block that stands before, in the order
    /// `blocks` gives the blocks of the file. So the rules a block is
    /// elaborated under are a fact of the file, whatever order a run
    /// takes its blocks in: whoever elaborates a block gives it the
    /// names of exactly the blocks before it.
    pub(crate) rules: Rules,
    /// The place of each block added among them, by its address: a
    /// definition is above those of the blocks before its own in the
    /// order of the rules.
    pub(crate) order: HashMap<usize, u32, WordBuildHasher>,
}

impl Names {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds the names a block gives. A name the file has already keeps
    /// what it stood for.
    pub fn add(&mut self, elaborated: &Elaborated) {
        if let Some(block) = &elaborated.block {
            let place = self.order.len() as u32;
            self.order.insert(Arc::as_ptr(block) as usize, place);
        }
        for rule in &elaborated.rules {
            self.rules = self.rules.with(Arc::clone(rule));
        }
        for export in &elaborated.exports {
            let member = elaborated.block.as_ref().zip(export.member);
            if let Some((block, member)) = member {
                self.types.insert(
                    (Arc::as_ptr(block) as usize, member),
                    export.constructors.clone(),
                );
            }
            self.entries
                .entry(export.name.clone())
                .or_insert_with(|| Named {
                    statement: export.statement,
                    member: member.map(|(block, member)| (Arc::clone(block), member)),
                });
        }
    }
}
