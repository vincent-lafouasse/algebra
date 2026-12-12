# ShadowRealm

This folder is a waiting room. It holds modules that are within the library's foreseeable scope
but not yet being worked on. Each one is already stated as stubs, so its place and its
prerequisites are settled, but it is not built. When it is time to work on one, it moves into
the main tree.

The folder mirrors the root: `ShadowRealm/Core/A/B.lean` belongs at `Core/A/B.lean`, and its
imports already use the final paths. Most of the files continue the order theory in `Core`,
covering closure operators, fixed-point theorems, Zorn's lemma, completions and Heyting algebras.
The rest extend the group theory in `Algebra`, covering products, commutators, solvable groups,
semidirect products and free groups. Their entries in [ROADMAP.md](../ROADMAP.md) are marked ○.
