# Handoff

State of the repository and of the working arrangement, written at the end of a long assistant
session (2026-12-15). Read this first, then `.claude/CLAUDE.md`, then the memory index (loaded
automatically). Where this file and a memory disagree, the memory is newer.

## 1. What the repository is

A from-scratch Lean 4 library of abstract algebra, built on Lean core alone, **never importing
Mathlib**, but mirroring it: Mathlib's file paths, declaration names, namespaces and statement
shapes, all inside `namespace My`. Working name of the eventual monorepo: "Posslib". A separate
Tao *Analysis I* repository (on Mathlib) is planned and distinct.

- Toolchain: `lean-toolchain` (v4.36.0). Dependency: Batteries only (for the env linters).
- Libraries (`lakefile.toml`): `Base` (meta-Lean: `lemma`, future `to_additive`), `Core`
  (logic, functions, sets, quotients, order, topology; imports only core), `Algebra` (groups and
  beyond), `Exercises` (not a default target), `Tools` (Detective, the import-graph tool; not a
  default target). `Applications/` is a plan (README only).
- `ShadowRealm/`: all-stub modules that nothing imports wait here, same paths as the main tree,
  not built. Bringing a file back moves its `.claude/files.md` row to the main table.
- Lake options: `linter.all = true`, `warn.sorry = false` (stubs are counted by `check.py`).
- Size at handoff: about 10,000 lines in `Core`, 8,000 in `Algebra`, 2,700 in `ShadowRealm`.
  `check.py`: **2496 postulated**, nothing conditional.

### Where things are documented

| File | What |
|---|---|
| `README.md` | prose overview, directory level only |
| `ROADMAP.md` | the main line (milestones 0–14), tracks, themes, side quests, infrastructure; **"Deferred stubs: missing infrastructure"**, **"Layout: deferred translocations"**, "Decisions pending". Statuses coarse: ✓ ◐ ○ · ; ⇒ hard / → soft prerequisites |
| `.claude/files.md` | one row per built file: content, Mathlib counterpart; ShadowRealm section |
| `.claude/CLAUDE.md` | standing working notes (keep files.md and ROADMAP current) |
| `.claude/stub-survey.md` | the Mathlib stub survey: conventions, batch log A–F, tools |
| `references.bib`, `local_ref/` | bibliography; local reference material |

### Commands

```
lake build                                  # Base, Core, Algebra
uv run scripts/check.py                     # proved / postulated / CONDITIONAL per file
uv run scripts/check.py -v | --why NAME     # postulates and what rests on them
bash scripts/lint.sh                        # Batteries env linters (docBlame ignored), cached
uv run scripts/api.py && open api/index.html   # declaration browser (api/data.js generated)
scripts/deps.sh --open                      # import graph viewer via Detective (deps/)
```

`python3 scripts/check.py` also works. `.claude/launch.json` has a "viewers" config (static
server on 8765) for the `api/` and `deps/` pages.

## 2. The working arrangement (hard rules)

The memory directory holds each rule with its reason; this is the digest. Breaking the first
two has caused real anger; they are not negotiable.

1. **Never implement.** All Lean after `:=` / `where` is the owner's. Stubs are statements
   ending in `sorry`. Exceptions: class/structure fields (part of the statement); bodies of
   pure naming definitions — a Prop predicate or an `abbrev` that only names a `Prop`, written
   exactly as Mathlib does (e.g. `MulLeftMono := CovariantClass M M (· * ·) (· ≤ ·)`, which must
   stay transparent for instances to work); glue scripts when asked. When a change breaks the
   owner's proofs, they become `sorry` and the report says which, with the old proofs in git.
2. **No spoilers.** No proof bodies in chat unless explicitly asked. "I don't get it" gets the
   idea and the statements needed, never code for the goal; mechanics shown on other examples.
   Stub comments state intent, never routes. Reviews cover only what changed; never volunteer
   routes for open lemmas.
3. **Never commit, never offer to.** The owner commits (often in small steps; `git log` is a
   good record of what was proved when).
4. **No new dependencies or large downloads** (Mathlib included) without an explicit yes.
   Mathlib source is cached at `~/.cache/mathlib4-src/Mathlib` — grep it; in chat, link
   Mathlib as permalinks at its commit.
5. **Track Mathlib exactly.** Names, argument order and implicitness, class assumptions.
   Check Mathlib master source before writing a stub. Every departure gets a comment:
   `-- Mathlib: …`, `(Mathlib: …)`, or `(not in Mathlib …)`, with the reason.
6. **Opaque API.** A new `def` is `sorry` plus an interface lemma (`_def`, `_apply`, `mem_…`),
   commented "(not in Mathlib, where the definition unfolds)" or "(Mathlib generates this with
   `simps`)". Only interface lemmas look inside a definition.
7. **Layout.** Flattening `X/*.lean` into `X.lean` is fine; content at a path Mathlib does not
   give it is not — record it in ROADMAP "Layout: deferred translocations".
8. **Docs.** Every new stub file: a ROADMAP row (with hard prerequisites) and a files.md row.
   ROADMAP terse: name future items, detail when the time comes. Repo prose is impersonal
   reference text: no "you", no "the user", no tutoring, no conversation residue.
9. **Style in anything added:** `λ x =>`, never `fun`; named constructors (`Singleton.mk …`),
   not `⟨…⟩`, in suggestions; never `_root_` (close and reopen namespaces instead).
10. **Reviews:** flag real problems and reasoning-level missed lemmas only; no
    rewrite-collapsing, no style nits, never suggest dropping `show`/`rfl`/eta steps.
11. **Agreement is not a request.** A "yes" to a review point is agreement; ask before acting
    on suggested restructuring. Proposed routes and refactors come with every lemma they need,
    stubbed and typechecked in scratch first.
12. **Tactic suggestions** change the reasoning; no automation that hides steps. No routes
    through Galois connections / adjunctions.
13. **Large jobs:** announce scope and size first; deliver in small reviewable batches.
14. **Token economy.** Long contexts are expensive for the owner. Use subagents for broad
    read-heavy sweeps, never read a subagent's raw output file, stop background work
    immediately when asked. Hand off to a fresh session rather than dragging a long one.

The owner: C/OCaml programmer, builds everything from scratch, learns by proving; wiping and
re-proving from stubs works well ("restub when something does not click"). Interest-driven:
whole areas may be skipped (not field theory: Galois is wanted).

## 3. Lean conventions and pitfalls specific to this repo

- **Root twins and dot notation.** `My.Setoid`, `My.Quot`, … have root-namespace twins; dot
  notation on them looks in the root namespace. Write `Setoid.comap f r`, `Quot.out q`,
  `classes r`, with a comment. Inside `namespace X`, a short name may resolve to `X.name`
  (this made `MulAut.conj_apply_eq_conj` a tautology until written `My.conj`).
- **Coercions are plain `CoeFun` instances**, unfolded at elaboration: `⇑e` *is* `e.toFun`.
  Hence five expected `synTaut` lint errors (`Equiv.toFun_as_coe`, `OrderHom.id_coe`,
  `MulEquiv.coe_toEquiv`, `MulEquiv.toFun_eq_coe`, `MonoidHom.toFun_eq_coe`): kept for the
  Mathlib names; they regain content once coercions go through a `FunLike`-style `@[coe]`.
  `@[nolint]` is a Batteries attribute, not available.
- **Proof terms inside statements** that rely on Mathlib defeq: replaced by explicit hypotheses
  or interface lemmas, with a comment (`subtypePerm_mul`, `forall_zpowers`, `lift_unique`).
- **Default-argument proofs** in Mathlib become plain arguments (commented).
- **Universes:** files declare `universe u v …` explicitly; new type variables may need them.
- `Decidable.*` lemmas whose instance is unused in the type need
  `set_option linter.extra.unusedDecidableInType false in` (the exemption only sees a root
  `Decidable`).
- `@[instance_reducible]` on `def`s of class type, as Mathlib (e.g.
  `Contravariant.toLeftCancelSemigroup`).
- Shell: macOS (BSD `sed`: no `\|` alternation, `sed -i ''`; no `cat -A`); zsh does not
  word-split `$VAR` — pass names inline. Python one-off edit scripts with `assert old in t`
  are the reliable way to splice text.

## 4. Tools written for the survey (`.claude/stub-survey/`)

- `cov.py` → `cov.json`: per repo file, the Mathlib files its header cites and which of their
  names are missing (snapshot; stale after the survey).
- `sig.py` / `sig2.py MATHLIB_REL_PATH name…`: Mathlib signatures; `sig2.py` resolves names
  declared inside `namespace` blocks. Example:
  `python3 -I .claude/stub-survey/sig2.py Algebra/Group/Opposite MulOpposite.op_pow`.
- `ins.py FILE ANCHOR TEXTFILE`: insert after a declaration.
- An ad-hoc extractor (not kept) turned a whole Mathlib file into stubs: section/variable
  skeleton, statements cut at `:=`, `lemma` → `theorem`, `fun` → `λ`, aliases restated in full
  with `(Mathlib: alias of …)`, existing names skipped. Rebuild it if another whole-file job
  comes up; check the result for missing classes and empty sections.

## 5. Recent history and current state

### Done in the last sessions

- **Relocation** (earlier): files moved to Mathlib paths; remaining mismatches recorded in
  ROADMAP "Layout: deferred translocations".
- **Stub survey** A–F plus `Order/Monoid` (log in `.claude/stub-survey.md`): every live
  Core/Algebra file compared with its Mathlib file(s), missing statements stubbed. 812 → 2510
  postulated. New files: `Core/Order/Bounds/Basic`, `Core/Order/Minimal`,
  `Core/Order/BooleanAlgebra/Basic`, `Algebra/Order/Monoid/Unbundled/Basic` (188 stubs; the
  first six `≤` lemmas, their additive copies and the ℕ/ℤ instances moved there from
  `Unbundled/Defs`, as in Mathlib). Skipped on purpose: deprecated names, `to_dual` aliases;
  blocked items listed in ROADMAP "Deferred stubs: missing infrastructure".
- **`IsConj`** now has Mathlib's definition `∃ c : αˣ, SemiconjBy (↑c) a b` over `Monoid`.
  Proofs that looked inside the old definition became `sorry` (`isConj_iff`,
  `isConj_iff_conj`, `IsConj.refl/symm/trans`); some are still open.
- Since then the owner proved the `Units` group structure (`Mul`, `One`, `Inv`,
  `instMonoid`, `instGroup`, `instCommGroupUnits`, `Units.mk_val`, …): see `git log`.

### Departure sweep (done, report retired)

An audit of 298 departure comments in 75 files found 12 whose reason was gone and 14 with no
recorded reason. Acted on: class requirements lowered to Mathlib's (`Group/Conj` and
`ConjClasses` over `Monoid`, `MulAction` over `Monoid`, `MonoidHom` over `MulOneClass`,
`IsMax`/`Maximal`/… over `LE`, the `CommSemigroup` lemmas of `Group/Basic`,
`normal_of_isMulCommutative` and `MulLECancellable` over `IsMulCommutative`, `\` lemmas over
`GeneralizedBooleanAlgebra`), `*`, `1`, `⁻¹` on `αᵐᵒᵖ` moved to `Algebra/Opposites` under
`[Mul α]` etc., `Commute` defined as `SemiconjBy a b b`, `Set.range` over `Sort`, missing
instances stubbed (`Setoid.completeLattice`, `GeneralizedBooleanAlgebra.toOrderBot`,
`MulOpposite.instNontrivial`/`instDecidableEq`/`instInhabited`, `Join.symm`/`Join.refl`).
Lost proofs: `inv_unique` (now Mathlib's `CommMonoid` statement), `normal_of_isMulCommutative`;
the `mul_left_comm` family is conditional on `CommMagma.to_isCommutative`. Not ready: ROADMAP
"Deferred stubs" (`Unique`, `IsEmpty`, `CompleteSemilatticeSup`/`Inf`). Held for the owner: the
pointwise `SMul α (Set β)` behind cosets (`Set.smulSet` is the owner's definition).

### Open threads

- Coset `•`: Mathlib's `Set.smulSet [SMul α β] : SMul α (Set β)` (`Pointwise/Set/Scalar`) in
  place of `Set.smulSet`/`Set.opSmulSet` over `[Mul α]`; the owner's decision.
- `αᵐᵒᵖ` is a monoid only through `instGroup`: `op_pow`, `Monoid.toOppositeMulAction` carry
  `[Group α]` until Mathlib's `instSemigroup`, `instMonoid`, … are stubbed.
- `Pointwise/Set`: `s⁻¹` and `1 : Set α` are global instances here, scoped to `Pointwise` in
  Mathlib.
- Infrastructure that unblocks the most deferred stubs: `to_additive` (all additive copies,
  `/` and `div`; ROADMAP "Infrastructure"), `Finset`/`Fintype` (Lagrange, milestone 2),
  `Pi` instances and orders, the `FunLike`/`MonoidHomClass` hierarchy, bringing
  `Core/Order/Defs/Unbundled` (`IsTrans`) back from `ShadowRealm/`.
- The main line: milestones 0 and 1 done; next choices are 2 (Lagrange, needs a cardinality
  layer), 3 (Noether 2/3, correspondence, stubbed in `QuotientGroup/Basic`) or 9 (rings,
  needs `to_additive`). The owner picks.

## 6. Lessons from this session

- **Departure comments expire.** When infrastructure lands, grep the `not in Mathlib` /
  `Mathlib:` comments that waited on it and re-check them. A name-coverage survey does not
  compare existing definitions with Mathlib's shape; that has to be done on purpose.
- **Explain provenance with evidence.** When the owner questions code they do not recognise,
  `git blame` plus the session transcripts (`~/.claude/projects/-Users-poss-code-lean-algebra/
  *.jsonl`, search assistant `tool_use` inputs) settle who wrote it.
- **Check what the linter actually checks** before answering: `synTaut` compares elaborated
  `Expr`s structurally (after coercion unfolding), not `Syntax`, not up to defeq.
- Body scan after any stubbing job:
  `git diff -U0 | grep '^+  [a-z]' | grep -v sorry` should show only class fields; also grep
  the diff for `_root_` and `\bfun\b`.
