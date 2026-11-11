# Architecture

The compiler is ten crates. A dependency points down this table, and no
crate depends on one below it.

| Crate | Holds | Depends on |
|---|---|---|
| `luminus_structures` | the structures every crate uses | nothing |
| `luminus_terms` | core terms, their constructors, the signature | structures |
| `luminus_kernel` | the rules of the language, once, and the check of a finished definition | terms, structures |
| `luminus_syntax` | tokens and the tree of the source | structures |
| `luminus_diagnostics` | errors as data | structures |
| `luminus_decide` | the search that decides a hole | terms, structures |
| `luminus_elaborator` | the source into terms | syntax, terms, kernel, decide, diagnostics, structures |
| `luminus_cache` | what a run keeps for the next | terms, structures |
| `luminus_backend` | erasure and code | terms, kernel, structures |
| `luminus_cli` | the program `luminus` | all of them |

The elaborator elaborates: it turns the source into terms, searches and
proposes. The kernel verifies: it holds the rules, and a definition enters
the signature only through it. Whoever needs a rule calls the kernel. The
kernel calls nothing above it.
