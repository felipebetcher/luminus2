# The reduced form

What the checker reads of the source, between the syntax tree and the
checker. The syntax tree is read here and nowhere else in the checker:
`luminus_names`, the checker's crates and what they hand each other name
the nodes of this crate, never those of the tree.
