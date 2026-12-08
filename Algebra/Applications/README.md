# Applications

Leaf modules: nothing in `Algebra` imports them. Puzzles, chemistry and physics built on the
library. Same scope rule as `Algebra`: no limits, no ε, no analytic derivatives.

Nothing here yet; this is the roadmap. Legend as in `ROADMAP.md`: ⇒ hard prerequisite,
→ soft.

## The user's ideas

- **The Rubik's cube**: the cube group as an index-12 subgroup of `(ℤ₃⁷ ⋊ S₈) × (ℤ₂¹¹ ⋊ S₁₂)`;
  the three invariants (twist, flip, parity). ⇒ `Prod`, `SemidirectProduct`, `Perm.sign`,
  `Commutator`, `ℤ ⧸ nℤ`, `closure`.
- **Point groups and molecule symmetry**: character tables (`C₂ᵥ`, `C₃ᵥ`, `T_d`), the reduction
  formula (vibrational modes, orbital symmetry), point groups in `O(3)` acting on a molecule.
  ⇒ characters (13), ℂ or `ℚ(√3)`; `O(3)` ⇒ ℝ³.
- **Finite-dimensional QM**: qubits, the Pauli group, spin, Hermitian and unitary operators,
  tensor products. ⇒ inner product spaces over ℂ, the finite-dimensional spectral theorem.
  → Anticommutation (`ROADMAP.md`).

## Suggested

Chemistry:
- **Counting isomers**: dichlorobenzenes, substituted methanes; Burnside, Pólya's cycle index.
  ⇒ actions, Burnside (5).
- **Chirality, stereoisomers**: chiral ⇔ point group in `SO(3)`; tartaric acid (2 + meso).
  ⇒ isomer counting, point groups.
- **Hückel theory, aromaticity**: ring orbitals as eigenvalues of a circulant matrix, `4n + 2`.
  ⇒ characters of `ℤ ⧸ nℤ`, roots of unity, eigenvalues.
- **Selection rules**: `Γᵢ ⊗ Γ_μ ⊗ Γ_f ∋ A₁`; IR and Raman activity. ⇒ point groups,
  `char_tensor`.
- **Balancing chemical equations**: the kernel of an integer matrix over ℚ. ⇒ linear maps,
  kernels.

Physics:
- **Crystallographic restriction**: lattice rotations have order 1, 2, 3, 4, 6; the 32
  crystallographic point groups. ⇒ matrices over ℤ, trace.
- **Spin, angular momentum**: representations of `sl₂`, ladder operators, Clebsch–Gordan.
  ⇒ Lie algebras (14), characters.
- **Fermions and bosons**: Slater determinants in the exterior algebra (Pauli exclusion), the
  symmetric algebra. ⇒ exterior algebra.
- **Quantum information**: no-cloning, teleportation, CHSH (classical `≤ 2`, quantum `2√2`).
  ⇒ finite-dimensional QM.

Mathematics:
- **Linear codes**: Hamming codes over `𝔽₂`; → stabilizer codes, the Pauli group.
  ⇒ vector spaces over `ZMod 2`.
