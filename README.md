# algebra

Abstract algebra in Lean 4, built from the axioms up without Mathlib.

Everything is built on Lean's core alone, starting from functions and sets. Names,
namespaces, statements and file layout follow Mathlib, so Mathlib's documentation
doubles as a reference. Each file's header names the Mathlib files it mirrors. A declaration
that Mathlib keeps in another file carries that file's path in a comment, and declarations with
no Mathlib counterpart are marked "(not in Mathlib)".

## What is here

The library has two layers, on top of a meta-Lean library.

- **`Base`** holds commands and tactics that import only Lean (`lemma`, later `to_additive`).
  It is empty so far.
- **`Core`** holds what the algebra needs that is not algebra itself: functions and
  bijections, sets and images, quotients, and order theory up to complete lattices and
  Boolean algebras. It imports only `Base` and Lean's core, and `ℕ` and `ℤ` enter it as
  linear orders.
- **`Algebra`** builds groups on top of `Core`. It runs from semigroups and monoids
  through subgroups, cosets, quotient groups and the isomorphism theorems, then on to
  group actions, conjugation and ordered monoids.

Imports go one way, `Base → Core → Algebra`, then the applications.

Next to these:

- **`Exercises/`** holds exercise sheets stated with the library.
- **`Applications/`** shows the library at work on puzzles, chemistry, physics and solved
  problems, such as the Rubik's cube and finite-dimensional quantum mechanics. So far it is
  a plan.
- **`ShadowRealm/`** is a waiting room for modules in foreseeable scope but not yet being
  worked on. They are stated as stubs, mirror the main tree, and are not built.
- **`Tools/`** contains meta-Lean programs that read the compiled library, such as the
  import-graph tool Detective. It is not built by default.

[ROADMAP.md](ROADMAP.md) gives the order of the work: the milestones (Noether,
Lagrange, Jordan–Hölder, Sylow, rings, modules), and what each piece needs and leads to.
For a declaration-level view, see the API viewer below.

## Building

```
lake build
```

The library depends only on core Lean.
[Batteries](https://github.com/leanprover-community/batteries) is a development
dependency, used for linting only.

## Checking progress

An unproved declaration is a `sorry` stub. `check.py` counts proved declarations per
file and shows what still rests on a stub:

```
uv run scripts/check.py                 # per-file progress; exits 1 if anything is conditional
uv run scripts/check.py Algebra/Group   # only files whose path matches a regex
uv run scripts/check.py -v              # every postulate, and what each conditional declaration rests on
uv run scripts/check.py -a              # what uses `Quot.sound` and choice
uv run scripts/check.py --compact       # no blank lines or rules between directories
uv run scripts/check.py --why NAME      # the postulates one declaration rests on, and how
```

A declaration is *postulated* if its own source contains a `sorry`. It is
*conditional* if it has no `sorry` itself but depends on a postulated one. Any axiom
other than `propext`, `Quot.sound` and `Classical.choice` is reported as non-standard.

## Browsing

```
uv run scripts/api.py && open api/index.html
```

This opens a searchable page listing every declaration in `Core` and `Algebra`, with
its signature, its comment and whether it is proved.

```
scripts/deps.sh --open
```

This opens a page for exploring the import graph of `Base`, `Core` and `Algebra`. The main view
draws the whole graph, with directories as boxes. Each module is coloured by how much of it is
proved, on `check.py`'s scale. A red arrow from one module to another means the first uses a
stub (a `sorry`'d declaration) from the second, and a dashed red arrow means the same through
indirect imports. The search bar centres a module, and clicking one highlights what it depends
on and what depends on it. The frontier option marks unfinished modules whose imports are all
proved. Each module also has a page with its import trees, the modules that rebuild when it
changes, and the shortest import path to any other module. A health view lists roots missing
`Base`, redundant imports, and imports from a higher layer.

## Linting

```
scripts/lint.sh
```

This runs the Batteries environment linters on `Core` and `Algebra`, skipping
missing-docstring warnings. It reports unused arguments, badly formed `simp` lemmas,
ill-typed instances and similar problems.

## References

The BibTeX entries are in [`references.bib`](references.bib).

[AdMKU] J. Avigad, L. de Moura, S. Kong, and S. Ullrich, *Theorem Proving in Lean 4*, available at <https://lean-lang.org/theorem_proving_in_lean4/>.

[AM] J. Avigad and P. Massot, *Mathematics in Lean*, available at <https://leanprover-community.github.io/mathematics_in_lean/>.

[Bou70] N. Bourbaki, *Algèbre : Chapitres 1 à 3*, Éléments de mathématique, Hermann, Paris, 1970.

[Cal84] J. Calais, *Éléments de théorie des groupes*, Presses Universitaires de France, Paris, 1984.

[Cay89] A. Cayley, “On the Theory of Groups”, *American Journal of Mathematics* **11** (1889), no. 2, 139–157, <https://doi.org/10.2307/2369415>.

[DF04] D. S. Dummit and R. M. Foote, *Abstract Algebra*, 3rd ed., John Wiley & Sons, Hoboken, NJ, 2004.

[dMU21] L. de Moura and S. Ullrich, “The Lean 4 Theorem Prover and Programming Language”, in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science **12699**, Springer, 2021, 625–635, <https://doi.org/10.1007/978-3-030-79876-5_37>.

[DMG+21] C. Deschamps, F. Moulin, Y. Gentric et al., *Maths MPSI-MP2I : Tout-en-un*, 6th ed., Dunod, Paris, 2021.

[Dup96] P. Dupuy, “La vie d'Évariste Galois”, *Annales scientifiques de l'École normale supérieure* (3) **13** (1896), 197–266, <https://doi.org/10.24033/asens.427>; transcription on Wikisource: <https://fr.wikisource.org/wiki/La_vie_d%E2%80%99%C3%89variste_Galois>.

[FGN] S. Francinou, H. Gianella, S. Nicolas, *Oraux X-ENS : Algèbre* (vols. 1–3), Cassini, Paris.

[Gal32] É. Galois, “Lettre à Auguste Chevalier” (29 May 1832), *Revue encyclopédique* **55** (1832), 568–576; <https://archive.org/details/revueencyclopd55jull/page/n595/mode/2up>; reprinted in *Journal de mathématiques pures et appliquées* **11** (1846), 408–415.

[Gou09] X. Gourdon, *Les maths en tête : Algèbre*, 2nd ed., Ellipses, Paris, 2009.

[Jor70] C. Jordan, *Traité des substitutions et des équations algébriques*, Gauthier-Villars, Paris, 1870, <https://archive.org/details/traitdessubsti00jorduoft>.

[LY99] E. H. Lieb and J. Yngvason, “The physics and mathematics of the second law of thermodynamics”, *Physics Reports* **310** (1999), no. 1, 1–96, <https://doi.org/10.1016/S0370-1573(98)00082-9>.

[mC20] The mathlib Community, “The Lean Mathematical Library”, in *Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs* (CPP 2020), ACM, 2020, 367–381, <https://doi.org/10.1145/3372885.3373824>. The Lean 4 library this project tracks is at <https://github.com/leanprover-community/mathlib4>.

[mC-docs] The mathlib Community, *Mathlib documentation*, <https://leanprover-community.github.io/mathlib4_docs/>.

[PTA+] A. Paulino, D. Testa, E. Ayers, E. Karunus, H. Böving, J. Limperg, S. Gadgil, S. Bhat, *Metaprogramming in Lean 4*, <https://leanprover-community.github.io/lean4-metaprogramming-book/>.

[Per96] D. Perrin, *Cours d'algèbre*, Ellipses, Paris, 1996.

[Tao22] T. Tao, *Analysis I*, 4th ed., Texts and Readings in Mathematics 37, Springer, Singapore, 2022.
