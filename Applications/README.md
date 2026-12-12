# Applications

This folder shows the library being used. It holds puzzles, chemistry, physics and solved
problems, each worked out with the algebra built in `Core` and `Algebra`. There is no Lean here
yet, and this file is the plan.

Theorems of pure algebra are not applications. They belong in `Algebra/` at their Mathlib path,
even when nothing builds on them yet (for example Jordan–Hölder, Burnside's `pᵃqᵇ` theorem and
Wedderburn), and an application that showcases one imports it from there. The scope rule is the
same as for `Algebra`: no limits, no ε, and no derivatives in the analytic sense. Nothing in the
library imports this folder.

The applications serve three purposes:

1. **Explaining phenomena.** An algebraic theorem accounts for something observed, such as
   isomer counts, the `4n + 2` rule, or the absence of 5-fold crystal axes.
2. **Showing objects.** Computing and displaying what the library defines, for example by
   `#eval`-ing a character table, the Cayley table of `D₄` or the conjugacy classes of `S₄`.
   This requires computable definitions (`DecidablePred`, `Finset`, no `Classical.choice`). That
   decision gets made at the first such application.
3. **Testing the library.** Using it on concrete objects shows whether it works, and shows up
   missing lemmas, awkward statements and instances that fail to fire.

Prerequisites use the notation of [ROADMAP.md](../ROADMAP.md): ⇒ marks a hard prerequisite,
→ a soft one.

## Planned

- **The Rubik's cube**: the cube group as an index-12 subgroup of `(ℤ₃⁷ ⋊ S₈) × (ℤ₂¹¹ ⋊ S₁₂)`;
  the three invariants (twist, flip, parity). ⇒ `Prod`, `SemidirectProduct`, `Perm.sign`,
  `Commutator`, `ℤ ⧸ nℤ`, `closure`.
- **Point groups and molecule symmetry**: character tables (`C₂ᵥ`, `C₃ᵥ`, `T_d`), the reduction
  formula (vibrational modes, orbital symmetry), point groups in `O(3)` acting on a molecule.
  ⇒ characters (13), ℂ or `ℚ(√3)`; `O(3)` ⇒ ℝ³.
- **Neumann's principle**: a property of a molecule or crystal is invariant under its point
  group `G ⊆ O(3)`, so it lies in the fixed subspace `V^G = ⋂ ker(g − I)`. Dipoles: an inversion
  centre or two non-collinear axes force `p = 0`; polar groups `C₁`, `C_s`, `C_n`, `C_nv`. First
  with explicit matrices and kernels (over ℚ, `ℚ(√3)`), then
  `dim V^G = (1/|G|) Σ tr g` (`average_char_eq_finrank_invariants`). Higher properties on
  tensor powers: polarizability (rank 2), piezoelectricity (rank 3, none with an inversion
  centre), optical activity (pseudoscalar). ⇒ point groups as matrices, kernels; tensor
  products; → characters.
- **Crystallography: Bravais lattices, space groups, X-ray diffraction**:
  - *Lattices*: `Λ ≅ ℤ³` in ℝ³, a ℤ-module. The 14 Bravais lattices: point groups acting on `ℤ³`
    up to `GL₃(ℤ)` conjugacy, plus centring (P, I, F, C).
  - *Space groups*: `1 → Λ → G → P → 1`, `P` finite (crystallographic restriction). Split:
    `Λ ⋊ P`, the 73 symmorphic groups; non-split: screw axes, glide planes. Stretch: all 230 via
    `H²(P, ℝ³/Λ)`.
  - *Reciprocal lattice*: the dual `Λ* = Hom(Λ, ℤ)`; Bragg peaks at its points (Laue); F and I
    are each other's duals.
  - *Systematic absences*: the structure factor as a character sum over `Λ'/Λ` (centring),
    zero unless the character is trivial: I, `h + k + l` odd; F, mixed parity. Glides and screws:
    zonal and serial absences.
  - *Friedel's law*: `|F(h)| = |F(−h)|`, so diffraction sees the 11 Laue classes, not the 32
    point groups; absolute chirality needs anomalous scattering.
  - Out of scope: intensities, Fourier synthesis (analysis). Phases at rational positions are
    roots of unity.
  - ⇒ ℤ-modules, free abelian groups, `GL₃(ℤ)`, `SemidirectProduct`, group extensions, dual
    lattices, characters of finite abelian groups. → crystallographic restriction, crystal
    tensors.
- **LCAO, algebraic part**: everything after the integrals, with `H` and `S` given.
  - *Symmetry*: SALCs by the projections `P_Γ = (d_Γ/|G|) Σ_g χ_Γ(g)* g`; `H`, `S` commute with
    the point group, so by Schur they split into one block per irrep. The shape of an MO diagram
    (which AOs mix, degeneracies; water's `2a₁, 1b₂, 3a₁, 1b₁`) needs no integrals.
  - *Secular equation*: `H c = E S c`, `S` symmetric positive definite; reduced by Cholesky or
    Löwdin `S^{-1/2}`. Finite Rayleigh–Ritz: the minimum of `cᵀHc / cᵀSc` is the lowest
    eigenvalue.
  - *Special cases*: Hückel (`S = I`, `H = αI + βA`), extended Hückel (Wolfsberg–Helmholz
    `H_ij = K S_ij (H_ii + H_jj)/2`).
  - Out of scope: computing `S_ij`, `H_ij` (integrals over ℝ³); the variational bound against the
    true Hamiltonian (infinite-dimensional).
  - ⇒ characters (13), Schur, the finite-dimensional spectral theorem over an ordered field.
    → Hückel, matrix shell.
- **Finite-dimensional QM**: qubits, the Pauli group, spin, Hermitian and unitary operators,
  tensor products. ⇒ inner product spaces over ℂ, the finite-dimensional spectral theorem.
  → Anticommutation (`ROADMAP.md`).
- **Chemical thermodynamics, algebraic part**: no calculus, only linear algebra over ℚ.
  - *Reactions*: the element-by-species matrix `A`; balanced reactions are `ker A`. Over ℤ a
    lattice (molecules), over ℚ a vector space (moles). `dim ker A = #species − #elements`.
  - *Formation reactions are a ℚ-basis*: one per compound (`H₂ + ½ O₂ → H₂O`). A reaction's coordinates are
    its own compound coefficients. Over ℤ they span only after clearing denominators, and
    are not a ℤ-basis in general: ℚ is forced by "one mole".
  - *Hess's law*: a state function is a linear form on `ker A`, so
    `ΔrH = Σ ν_c ΔfH_c`; Born–Haber cycles. Path independence: a function on a graph is a
    potential difference iff it sums to zero around every cycle.
  - *`ΔfH(element) = 0` is a gauge*: shifting all enthalpies by a linear function of elemental
    composition changes no `ΔrH`; the shifts are the row space of `A`, the annihilator of
    `ker A`.
  - *`K` is a homomorphism* `(ker A, +) → (ℝ>0, ×)`: adding reactions multiplies `K`, scaling by
    `n` raises it to `n`; `ΔG° = −RT ln K` goes back to additive (→ `Multiplicative`,
    `to_additive`; the logarithm itself is analysis).
  - Out of scope (derivatives): Maxwell relations, Legendre transforms `U → H → F → G`,
    Gibbs–Duhem, Carathéodory.
  - ⇒ vector spaces over ℚ, kernel, rank, basis, dual space and annihilator; → balancing
    chemical equations.
- **Matrix shell**: an interactive calculator (`lean_exe`, `IO`) for the pedestrian parts, first
  diagonalisation. Exact arithmetic over ℚ and simple extensions (`ℚ(i)`, `ℚ(√d)`); the
  characteristic polynomial factored over ℚ, stopping where the roots leave reach. Certificates:
  any method finds `P`, `D`, Lean checks `A · P = P · D` and `P` invertible. ⇒ computable
  matrices (`Fin n → Fin n → K`, decidable equality, no `Classical.choice`), eigenvalues,
  polynomials over ℚ. → its own repo once it has a real interface or the library is extracted.
- **Oral problems (`XENS/`)**: solved exercises from Francinou–Gianella–Nicolas, *Oraux X-ENS*
  (`FrancinouOrauxXENS`), as self-contained nuggets, like the competition problems in Mathlib's
  `Archive/`. Practice happens in `Exercises/`; a finished, showcase-worthy solution lives here.
  A reusable lemma it needs goes to `Algebra/` at its Mathlib path; only the problem stays here.

## Candidates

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
  kernels. → chemical thermodynamics.
- **Entropy from order** (`LiebYngvason1999`): states form a commutative monoid (composing
  systems) with a preorder (adiabatic accessibility); entropy is the essentially unique additive,
  order-preserving map to ℝ. ⇒ ordered commutative monoids (Order theme); the uniqueness proof
  uses ℝ's completeness (`Core`).

Physics:
- **Crystallographic restriction**: lattice rotations have order 1, 2, 3, 4, 6; the 32
  crystallographic point groups. ⇒ matrices over ℤ, trace.
- **Crystal tensors, engineering**: Neumann's principle on symmetric tensors. Independent elastic
  constants (Hooke's law, rank 4): 21 triclinic, 5 hexagonal, 3 cubic, 2 isotropic (Lamé);
  conductivity and thermal expansion are scalar in a cubic crystal. ⇒ Neumann's principle,
  symmetric powers.
- **Spin, angular momentum**: representations of `sl₂`, ladder operators, Clebsch–Gordan.
  ⇒ Lie algebras (14), characters.
- **Harmonic oscillator, algebraically**: `[a, a†] = 1`, the ladder `|n⟩`, the spectrum
  `ħω(n + ½)`, Fock space as the span of the `|n⟩`. ⇒ the Weyl algebra, modules over it.
- **The hydrogen spectrum (Pauli 1926)**: the Runge–Lenz vector, the hidden `so(4)`, the `n²`
  degeneracy as a representation dimension. ⇒ Lie algebras (14), spin.
- **No finite-dimensional `[x, p] = iħ`**: the trace of a commutator is zero. ⇒ trace (fast
  track 6).
- Out of scope: the position representation (`ψ(r)`, `p = −iħ∇`, `L²`), completeness of the
  spectrum.
- **Fermions and bosons**: Slater determinants in the exterior algebra (Pauli exclusion), the
  symmetric algebra. ⇒ exterior algebra.
- **Quantum information**: no-cloning, teleportation, CHSH (classical `≤ 2`, quantum `2√2`).
  ⇒ finite-dimensional QM.

Bridges from agrégation developments (the theorems live in `Algebra`, see `ROADMAP.md` 8, 13;
here only their use):
- **Rotations of the cube ≅ `S₄`, of the tetrahedron ≅ `A₄`**: the point groups `O` and `T`
  proved. → point groups.
- **The character table of `S₄`**: the table of `T_d` (methane). → point groups, selection rules.
- **Molien's theorem**: invariant polynomials of all degrees at once by a character average.
  → Neumann's principle, crystal tensors.

Mathematics:
- **Furstenberg's proof of the infinitude of primes**: the topology on ℤ generated by arithmetic
  progressions; nonempty open sets are infinite, progressions are clopen. ⇒ topology (`Core`).
- **Linear codes**: Hamming codes over `𝔽₂`; → stabilizer codes, the Pauli group.
  ⇒ vector spaces over `ZMod 2`.
