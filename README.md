# algebra

Group theory in Lean 4, from the axioms up, without Mathlib.

Names, statements, namespaces and file layout follow Mathlib. Each file's header names the
Mathlib files it mirrors; declarations with no Mathlib counterpart are marked "(not in Mathlib)".

## Layout

What each file needs and where it leads: [ROADMAP.md](ROADMAP.md).

`Core` holds the foundations that are not algebra (functions, bijections, sets, order) and
imports nothing but core; `Algebra` is built on it.

Files that are all stubs and that nothing imports wait in [`ShadowRealm/`](ShadowRealm/README.md),
which mirrors the tree and is not built.

| File | Contents | Mathlib |
|---|---|---|
| `Core/Logic/Function.lean` | injective/surjective/bijective, `surjInv`, `invFun`, `swap` | `Logic/Function/{Defs,Basic}` |
| `Core/Logic/Function/Conjugate.lean` | `Function.Semiconj`, `Function.Commute` | `Logic/Function/Conjugate` |
| `Core/Logic/Equiv.lean` | bijections `α ≃ β`, permutations `Equiv.Perm α` | `Logic/Equiv/Defs` |
| `Core/Logic/Relation.lean` | `ReflTransGen`, `EqvGen`, `Join`; `Quot.eq` for any relation | `Logic/Relation`, `Data/Quot` |
| `Core/Basic/Nontrivial/Defs.lean` | `Nontrivial α`: two distinct elements | `Basic/Nontrivial/Defs` |
| `Core/Basic/Finite/Defs.lean` | `Finite α` (in bijection with some `Fin n`), `Infinite α`, `Set.Finite` | `Basic/Finite/Defs` |
| `Core/Data/Fin/Embedding.lean` | pigeonhole: `Fin m ≃ Fin n` forces `m = n` | `Data/Fin/Embedding` |
| `Core/Data/Set.lean` | `Set α`, `{x \| p x}`, `⊆` (= `≤`, a partial order), `{a}`, `univ`, `∅`, `∩ ∪ \`, `↥s`, `Set.Nonempty`, `Set.Pairwise` | `Data/Set/{Defs,Basic}` |
| `Core/Basic/SetLike/Basic.lean` | `SetLike A B`: structures with an injective coercion to `Set B`; `ext'`, `mem_coe`; `≤` as inclusion (`IsMemLE`, `PartialOrder.ofSetLike`) | `Basic/SetLike/Basic` |
| `Core/Basic/ExistsUnique.lean` | `∃! x, p x` and `∃! x ∈ s, p x` (core has no `∃!`) | `Basic/ExistsUnique` |
| `Core/Data/Set/Image.lean` | images `f '' s`, preimages `f ⁻¹' t`, `range f`, `Set.image_preimage` | `Data/Set/{Defs,Operations,Image,Lattice/Image}` |
| `Core/Data/Set/Lattice.lean` | `Set α` as a complete lattice (`⊔ = ∪`, `sSup` = union of a family) and a Boolean algebra (`sᶜ`) | `Order/BooleanAlgebra/Set`, `Data/Set/Lattice` |
| `Core/Data/Set/Function.lean` | `MapsTo`, `InjOn`, `SurjOn`, `BijOn`, `EqOn`, `InvOn`, `BijOn.equiv` | `Data/Set/Function` |
| `Core/Data/Int.lean` | `Int.induction_on`, `negSucc` stepping facts | `Data/Int/Init` |
| `Core/Data/Quot.lean` | `⟦a⟧`, `Quotient.eq`, `Quotient.map₂`, `Quotient.out` | `Data/Quot` |
| `Core/Order/Notation.lean` | `⊥`, `⊤`, `⊓`, `⊔`, `ᶜ` | `Order/Notation` |
| `Core/Order/Defs/PartialOrder.lean` | `Preorder`, `PartialOrder`, `<` (`lt_iff_le_not_ge`) | `Order/Defs/PartialOrder` |
| `Core/Order/Defs/LinearOrder.lean` | `LinearOrder`: total, decidable `≤`, `min`/`max`/`compare` | `Order/Defs/LinearOrder` |
| `Core/Order/Basic.lean` | `Preorder.lift`, `PartialOrder.lift`: an order pulled back along a function | `Order/Basic` |
| `Core/Order/Monotone/Defs.lean` | `Monotone`, `Antitone`, `StrictMono` | `Order/Monotone/Defs` |
| `Core/Order/GaloisConnection/Defs.lean` | `GaloisConnection l u`, `GaloisInsertion` | `Order/GaloisConnection/Defs` |
| `Core/Order/Hom/Basic.lean` | order isomorphisms `α ≃o β`, order homs `α →o β`, the order on subtypes, `Set.Ici`, `Set.Icc` | `Order/Hom/Basic`, `Order/Basic`, `Order/Interval/Set/Defs` |
| `Core/Order/BoundedOrder.lean` | `OrderTop`, `OrderBot`, `BoundedOrder`, `le_top`, `bot_le`, `inf_top_eq`, … | `Order/BoundedOrder/Basic`, `Order/BoundedOrder/Lattice` |
| `Core/Order/Lattice.lean` | `SemilatticeSup`, `SemilatticeInf`, `Lattice`, `DistribLattice` | `Order/Defs/Lattice` |
| `Core/Order/BooleanAlgebra/Defs.lean` | `GeneralizedBooleanAlgebra`, `BooleanAlgebra`: complements `xᶜ`, De Morgan | `Order/BooleanAlgebra/{Defs,Basic}`, `Order/Heyting/Basic` |
| `Core/Order/CompleteLattice/Defs.lean` | `sSup`, `sInf`, `CompleteLattice` | `Order/SetNotation`, `Order/CompleteLattice/Defs` |
| `Core/Order/Max.lean` | `IsMax`, `IsTop`, `Maximal` | `Order/Max`, `Order/Minimal` |
| `Core/Order/Antichain.lean` | `IsAntichain r s`: pairwise unrelated; maximal elements form an antichain | `Order/Antichain` |
| `Core/Order/Cover.lean` | the covering relation `a ⋖ b` (Hasse edges), weak covering `a ⩿ b` | `Order/Defs/PartialOrder`, `Order/Cover` |
| `Core/Order/Atoms.lean` | `IsAtom`, `IsCoatom`, `IsSimpleOrder` | `Order/Atoms` |
| `Core/Order/Nat.lean` | `Nat` as a `LinearOrder` | `Data/Nat/Basic` |
| `Core/Order/Int.lean` | `Int` as a `LinearOrder` | `Data/Int/Order/Basic` |
| `Core/Order/Bounds/Defs.lean` | `upperBounds`, `BddAbove`, `IsLeast`, `IsLUB` and duals | `Order/Bounds/{Defs,Basic}` |
| `Core/Order/Disjoint.lean` | `Disjoint a b`, `Set.disjoint_left` | `Order/Disjoint`, `Data/Set/Disjoint` |
| `Core/Order/Setoid/Basic.lean` | `Setoid.ker f`, the first isomorphism theorem for sets | `Order/Setoid/Basic` |
| `Core/Order/Setoid/Partition.lean` | equivalence relations are partitions: `classes`, `mkClasses`, `IsPartition` | `Order/Setoid/Partition` |
| `Core/SetTheory/Cardinal/Finite.lean` | `Nat.card α`: the number of elements, `0` if infinite; without `Cardinal` | `SetTheory/Cardinal/Finite` |
| `Algebra/Regular/Defs.lean` | `IsLeftRegular`, `IsRightRegular` | `Algebra/Regular/Defs` |
| `Algebra/Group/Semigroup.lean` | `Semigroup`, `CommMagma`, `CommSemigroup`, cancellation mixins | `Algebra/Group/Semigroup` |
| `Algebra/Group/Monoid.lean` | `MulOneClass`, `Monoid`, `CommMonoid`, cancellative monoids | `Algebra/Group/Monoid` |
| `Algebra/Order/Monoid/Unbundled/Defs.lean` | `CovariantClass`, `MulLeftMono`, `MulLeftReflectLE` and siblings, additive copies; ℕ and ℤ instances | `Algebra/Order/Monoid/Unbundled/{Defs,Basic}` |
| `Algebra/Order/Monoid/Defs.lean` | `IsOrderedMonoid`, `IsOrderedCancelMonoid` | `Algebra/Order/Monoid/Defs` |
| `Algebra/Group/Defs.lean` | `Group`, `CommGroup`, `Group.toCancelMonoid`, finite cancellative monoids are groups | `Algebra/Group/Defs` |
| `Algebra/Group/Quasigroup.lean` | `Quasigroup`, `Loop`; groups are the associative loops | not in Mathlib |
| `Algebra/Group/MinimalAxioms.lean` | `Group.ofLeftAxioms`, `Group.ofRightAxioms` | `Algebra/Group/MinimalAxioms` |
| `Algebra/Group/Basic.lean` | monoid rearrangements, then cancellation, inverses | `Algebra/Group/{Defs,Basic}` |
| `Algebra/Group/Commute.lean` | `Commute a b` | `Algebra/Group/Commute/{Defs,Basic}` |
| `Algebra/Group/Pow.lean` | `g ^ n` (Nat and Int) | `Algebra/Group/Defs`, `…/Basic` |
| `Algebra/Group/Hom.lean` | monoid homomorphisms `M →* N` (`map_inv`, `mk'` for groups) | `Algebra/Group/Hom/Defs` |
| `Algebra/Group/Equiv.lean` | isomorphisms `G ≃* H` | `Algebra/Group/Equiv/Defs` |
| `Algebra/Group/Opposite.lean` | the opposite group `Gᵐᵒᵖ` | `Algebra/Opposites`, `Algebra/Group/Opposite` |
| `Algebra/Notation/Bracket.lean` | the notation `⁅x, y⁆` | `Algebra/Notation/Bracket` |
| `Algebra/Group/Units/Defs.lean` | units `Mˣ`, a group; `IsUnit` | `Algebra/Group/Units/Defs` |
| `Algebra/Group/Units/Equiv.lean` | translations `Equiv.mulLeft`/`mulRight`, `Group.mulLeft_bijective` | `Algebra/Group/Units/Equiv` |
| `Algebra/Group/End.lean` | the group `Perm α`, how translations compose, `MulAut G`, `MulAut.conj` | `Algebra/Group/End` |
| `Algebra/Group/Conj.lean` | `IsConj`, `ConjClasses`, `conjugatesOf` | `Algebra/Group/Conj` |
| `Algebra/Group/Pointwise/Set.lean` | products of sets `s * t` | `Algebra/Group/Pointwise/Set/Basic` |
| `Algebra/Group/Subgroup/` | `Subgroup`, `≤`, `⊥ ⊤ ⊓ ⊔`, `ker`, `range`, `map`, `comap`, `subgroupOf`, `zpowers`, `closure`, `Subgroup.gi`, `Normal`, `normalClosure`, `H * N` | `Algebra/Group/Subgroup/` |
| `Algebra/GroupTheory/Center.lean` | `center G` | `GroupTheory/Subgroup/Center` |
| `Algebra/GroupTheory/Centralizer.lean` | `centralizer s` | `GroupTheory/Subgroup/Centralizer` |
| `Algebra/GroupTheory/Coset.lean` | `a • s` and `op a • s`, translating sets, left and right cosets, normal iff they agree, `leftRel`, `G ⧸ H` as the set of left cosets (`QuotientGroup.mk`, `eq`, `induction_on`), `G ≃ (G ⧸ H) × H` | `GroupTheory/Coset/{Defs,Basic}`, `Algebra/Group/Pointwise/Set/Basic` |
| `Algebra/Exact/Basic.lean` | exact pairs `Function.MulExact`; `ker g = range f` | `Algebra/Exact/Basic` |
| `Algebra/Quotient.lean` | the notation `A ⧸ b` (`HasQuotient`) | `Algebra/Quotient` |
| `Algebra/GroupTheory/QuotientGroup/` | `G ⧸ N` as a group, `lift`, `map`, the three isomorphism theorems, the correspondence theorem | `GroupTheory/QuotientGroup/{Defs,Basic}` |
| `Algebra/GroupTheory/Out.lean` | `Inn G`, `Out G`, `G ⧸ center G ≃* Inn G` | (not in Mathlib; uses `MulAut.conj.range`) |
| `Algebra/GroupTheory/GroupAction.lean` | `MulAction`, `orbit`, `stabilizer`, `orbitRel`, orbit–stabilizer, `toPerm`, Cayley | `Algebra/Group/Action/{Defs,Basic,End,Faithful}`, `GroupTheory/GroupAction/{Defs,Quotient}`, `GroupTheory/Perm/Subgroup` |
| `Algebra/GroupTheory/Simple.lean` | `IsSimpleGroup` | `GroupTheory/Subgroup/Simple` |
| `Exercises/` | exercise sheets, stated with the library above | |
| `Applications/README.md` | leaf applications (Rubik's cube, chemistry, finite-dimensional QM, …), outside `Algebra`'s Mathlib scope; roadmap only, no Lean yet | `Archive/` (the role, not the content) |

`Tools/` is a `lean_lib` of meta-Lean programs that read the compiled libraries; nothing in
`Core` or `Algebra` imports it, and it is not built by default.

| File | Contents |
|---|---|
| `Tools/Detective.lean` | Detective: the import graph: `lake exe detective` |

## Building

```
lake build
```

The library imports nothing but core Lean; [Batteries](https://github.com/leanprover-community/batteries)
is a development dependency, used only for linting.

## Import graph

```
scripts/deps.sh --open
```

builds the libraries, runs Detective (`lake exe detective`) and renders the import graph of `Core`
and `Algebra` with Graphviz into `.lake/detective/imports.svg` (`--open` opens it).

## Linting

```
scripts/lint.sh
```

runs the default Batteries environment linters on `Core` and `Algebra` (unused arguments,
unused `have`s, `simp` lemmas in bad form, tautological statements, ill-typed instances, …) and
ignores missing docstrings. It builds first and caches the report in `.lake/lint-cache` under a
hash of the sources.

## Status

Unproved declarations are `sorry` stubs. `check.py` reports progress and which declarations rest
on stubs:

```
uv run scripts/check.py                 # per-file progress; exits 1 and lists anything conditional
uv run scripts/check.py Algebra/Group   # only files whose path matches a regex (`re.search`)
uv run scripts/check.py -v              # also lists every postulate, and what each conditional one rests on
uv run scripts/check.py -a              # also lists what uses `Quot.sound` and choice
uv run scripts/check.py --compact       # no blank lines or rules between directories
uv run scripts/check.py --why NAME      # the postulates one declaration rests on, and how
```

Per file: proved / total for theorems and for definitions, with a ✓ on finished files. A
declaration is *postulated* if its own source has a `sorry`, *conditional* if it rests on a
postulate without one. Axioms other than `propext`, `Quot.sound` and `Classical.choice` are
reported as non-standard. The result is cached in `.lake/check-cache.tsv`.

## API overview

```
uv run scripts/api.py && open api/index.html
```

writes `api/data.js` (git-ignored) for the viewer in `api/`: every declaration in `Core` and `Algebra` with its signature
and comment, per file, with a search box (`/`) and filters by kind and by status (proved,
postulated, conditional, from `check.py`'s cache when it is up to date).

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
