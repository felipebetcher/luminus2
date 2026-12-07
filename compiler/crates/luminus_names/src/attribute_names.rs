//! The attributes of the language by name (`language/syntax.md`,
//! Attributes), and what the syntax alone says of each, read in one
//! place: by the finder of blocks, which runs before anything is
//! checked, and by the checker's table of attributes
//! (`luminus_checker_state`, `attributes.rs`), which says the arguments
//! and the place of each.
//!
//! One row of `attributes!` is the variant and the name the source
//! writes, so the name is spelled once. What the syntax reads of an
//! attribute is a method that names every variant, so an attribute added
//! answers it.
//!
//! Time: O(the attributes) for a name read, O(1) for the rest.

use luminus_abstract_syntax::Statement;

macro_rules! attributes {
    ($($variant:ident = $name:literal,)*) => {
        /// An attribute of the language.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum AttributeName {
            $($variant,)*
        }

        impl AttributeName {
            /// Every attribute, in the order of `language/syntax.md`.
            pub const ALL: &[Self] = &[$(Self::$variant,)*];

            /// The name the source writes.
            #[must_use]
            pub const fn written(self) -> &'static str {
                match self {
                    $(Self::$variant => $name,)*
                }
            }
        }
    };
}

attributes! {
    Inline = "inline",
    RarelyCalled = "rarely_called",
    Tag = "tag",
    Budget = "budget",
    Role = "role",
    OperationOnValues = "operation_on_values",
    Instance = "instance",
    UnfoldsOnlyWhenClosed = "unfolds_only_when_closed",
    Polarity = "polarity",
    Depth = "depth",
    Log = "log",
}

impl AttributeName {
    /// The attribute a name written stands for; none where it is no
    /// attribute.
    #[must_use]
    pub fn named(text: &str) -> Option<Self> {
        Self::ALL
            .iter()
            .copied()
            .find(|name| name.written() == text)
    }

    /// Whether the attribute puts what it stands before in a table the
    /// checker reads where no name shows it: the table of instances, and
    /// the run's table of roles (`language/tokens.md`, From where an
    /// instance counts). Such a declaration ahead opens a stretch that
    /// its definition closes (`blocks.rs`).
    #[must_use]
    pub(crate) const fn read_through_a_table(self) -> bool {
        match self {
            Self::Instance | Self::Role => true,
            Self::Inline
            | Self::RarelyCalled
            | Self::Tag
            | Self::Budget
            | Self::OperationOnValues
            | Self::UnfoldsOnlyWhenClosed
            | Self::Polarity
            | Self::Depth
            | Self::Log => false,
        }
    }
}

/// The attributes written before a statement of the top level that are
/// attributes of the language, each with its node.
pub(crate) fn written(
    statement: Statement<'_>,
) -> impl Iterator<Item = (AttributeName, luminus_abstract_syntax::Node)> {
    statement
        .attributes(statement.root())
        .into_iter()
        .flatten()
        .filter_map(move |node| {
            AttributeName::named(statement.text(statement.attribute(node).name))
                .map(|name| (name, node))
        })
}
