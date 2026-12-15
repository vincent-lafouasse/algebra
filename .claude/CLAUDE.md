# Working notes

A from-scratch Lean 4 algebra library on Lean core alone (Batteries only, for the env linters),
**never importing Mathlib**, but mirroring Mathlib's paths, names, namespaces and statement
shapes inside `namespace My`. The working arrangement (never implement, no spoilers, never
commit, Mathlib fidelity, house style) is in the auto-loaded memory.

Import direction (settled): `Base → Core → Algebra → Applications`. A module imports only
modules of its own library or of earlier ones; `Core` never imports `Algebra`. `Algebra` is a
floor: a wider scope (`Analysis`) would come after it, never before; that change waits until
the scope widens.

## Where things are

- `README.md`: prose overview, directory level only.
- `ROADMAP.md`: main line, tracks, themes, side quests, infrastructure; "Deferred stubs:
  missing infrastructure", "Layout: deferred translocations", "Open threads", "Decisions
  pending". Statuses coarse (✓ ◐ ○ ·); ⇒ hard / → soft prerequisites. `check.py` has the
  numbers.
- `.claude/files.md`: per-file index of the built libraries with their Mathlib counterparts;
  ShadowRealm section.
- `.claude/stub-survey.md` (+ `.claude/stub-survey/` tools): the Mathlib stub survey and the
  departure sweep: conventions, tools, logs, for rerunning.
- `.claude/tag-audit.md` (+ `.claude/tag-audit/` tools): checks that each declaration names the
  Mathlib file it lives in when that is another module (per-declaration tags, header citations).
- `ShadowRealm/`: all-stub modules nothing imports, same paths as the main tree, not built.
- `references.bib`, `local_ref/`: bibliography and local reference material.
- Mathlib source cache: `~/.cache/mathlib4-src/Mathlib`.

## Keeping the docs current

- Keep `.claude/files.md` current. The README stays at directory level.
- Every new stub file gets a row in `ROADMAP.md` with its hard prerequisites, and a row in
  `.claude/files.md`. Statuses in ROADMAP stay coarse.
- Bringing a file back from `ShadowRealm/` moves its row from the ShadowRealm section of
  `.claude/files.md` to the main table.

## Commands

```
lake build                                  # Base, Core, Algebra
uv run scripts/check.py                     # proved / postulated / CONDITIONAL per file
uv run scripts/check.py -v | --why NAME     # postulates and what rests on them
bash scripts/lint.sh                        # Batteries env linters (docBlame ignored), cached
uv run scripts/api.py && open api/index.html   # declaration browser (api/data.js generated)
scripts/deps.sh --open                      # import graph viewer via Detective (deps/)
```

`.claude/launch.json` has a "viewers" config (static server on 8765) for `api/` and `deps/`.
Lake options: `linter.all = true`, `warn.sorry = false` (stubs are counted by `check.py`).

After any stubbing or moving job: `git diff -U0 | grep '^+  [a-z]' | grep -v sorry` shows only
class fields and verbatim moves; grep the diff for `_root_` and `\bfun\b`; compare `check.py -v`
before and after (no proved declaration lost or newly conditional unless intended).

## Lean conventions and pitfalls

- **Root twins and dot notation.** `My.Setoid`, `My.Quot`, … have root-namespace twins; dot
  notation on them looks in the root namespace. Write `Setoid.comap f r`, `classes r`, with a
  comment, or add a root alias: `export My.Quot (out)` inside a root `namespace Quot` (end of
  `Core/Data/Quot`) makes `q.out` work, also on `G ⧸ H`, without a new declaration. Inside
  `namespace X`, a short name may resolve to `X.name` (this made `MulAut.conj_apply_eq_conj` a
  tautology until written `My.conj`).
- **Coercions are plain `CoeFun` instances**, unfolded at elaboration: `⇑e` *is* `e.toFun`.
  Hence five expected `synTaut` lint errors (`Equiv.toFun_as_coe`, `OrderHom.id_coe`,
  `MulEquiv.coe_toEquiv`, `MulEquiv.toFun_eq_coe`, `MonoidHom.toFun_eq_coe`), kept for the
  Mathlib names. `synTaut` compares elaborated `Expr`s structurally (after coercion unfolding),
  not up to defeq. `@[nolint]` is a Batteries attribute, not available.
- **Proof terms inside statements** that rely on Mathlib defeq are replaced by explicit
  hypotheses or interface lemmas, with a comment (`subtypePerm_mul`, `forall_zpowers`,
  `lift_unique`). Default-argument proofs become plain arguments (commented).
- **Stub `def`s drop section variables** their type does not mention: with a `sorry` body,
  `def orbitRel : Setoid α` loses `G` and its instances (`include` does not help). Spell the
  binders out in the signature (`MulAction.orbitRel`).
- **Universes:** files declare `universe u v …` explicitly; new type variables may need them.
- `Decidable.*` lemmas whose instance is unused in the type need
  `set_option linter.extra.unusedDecidableInType false in`.
- `@[instance_reducible]` on `def`s of class type, as Mathlib.
- **Instance diamonds from stubs.** An instance whose data is `sorry` is defeq to nothing: a new
  instance overlapping an existing one passes the existing one through
  (`Setoid.completeLattice`: `toPartialOrder := inferInstance`). Core's `instSMulOfMul` gives
  `SMul M M` alongside `Monoid.toMulAction`.
- **Departure comments expire.** When infrastructure lands, grep the `not in Mathlib` /
  `Mathlib:` comments that waited on it and re-check them against Mathlib's shape.
- **Provenance:** `git blame` plus the session transcripts
  (`~/.claude/projects/-Users-poss-code-lean-algebra/*.jsonl`, assistant `tool_use` inputs)
  settle who wrote a piece of code.
- Shell: macOS (BSD `sed`: no `\|` alternation, `sed -i ''`); zsh does not word-split `$VAR`.
  Python edit scripts with `assert old in t` are the reliable way to splice text.
