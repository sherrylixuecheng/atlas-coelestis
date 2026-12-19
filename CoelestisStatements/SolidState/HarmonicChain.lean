import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# SS-30 · Harmonic lattice dynamics of the monatomic and diatomic chain (statement)

**Theory.** In the harmonic approximation the atoms of a crystal move under linear restoring
forces `F = -Φ u`, with `Φ` the force-constant matrix. For a periodic lattice, Bloch's theorem
(SS-04) reduces Newton's equations `M ü = F` to one small eigenvalue problem per wave number `k`:
a Bloch wave `u_n = A e^{i(k a n - ω t)}` solves them exactly when `ω²` is an eigenvalue of the
mass-weighted dynamical matrix `D(k)`. The textbook models are the one-dimensional chains with
nearest-neighbour springs.

**Setting.**
* Cells are indexed by `n ∈ ℤ`, lattice spacing `a`, phase per cell `q = k a`; the Bloch wave is
  `chainBlochWave q n = exp(i q n)`. The `N`-cell periodic (Born–von Kármán) chain is the set of
  `N`-periodic displacement fields; the allowed wave numbers are `k = 2π j / (N a)`, `j ∈ ℤ`.
* **Monatomic chain:** one atom of mass `M` per cell, springs `C` between neighbours; force
  `monatomicForce C u n = C (u_{n+1} - 2 u_n + u_{n-1})`.
* **Diatomic chain:** cell `n` holds an atom of mass `M₁` (displacement `u_n`) and one of mass `M₂`
  (displacement `v_n`), all springs equal to `C`, alternating `u_n – v_n – u_{n+1}`; forces
  `C (v_n + v_{n-1} - 2 u_n)` on `u_n` and `C (u_{n+1} + u_n - 2 v_n)` on `v_n`. The Bloch
  dynamical matrix (not mass-symmetrized, so that `D(q) (A, B) = ω² (A, B)` is Newton's law) is
  `D(q) = [[2C/M₁, -C(1 + e^{-iq})/M₁], [-C(1 + e^{iq})/M₂, 2C/M₂]]`.
* **Branches:** with `Δ(q) = (1/M₁ + 1/M₂)² - 4 sin²(q/2)/(M₁ M₂)`,
  `ω²_ac = C(1/M₁ + 1/M₂) - C √Δ` and `ω²_opt = C(1/M₁ + 1/M₂) + C √Δ`.
* **Acoustic sum rule:** a real force-constant matrix `Φ` on any finite index set; uniform
  translation `1 = (1, …, 1)`; harmonic energy `E(u) = ½ uᵀ Φ u`.

**Assumptions** (explicit hypotheses): masses nonzero or positive (`hMass`, `hMassA`, `hMassB`),
spring constant nonnegative or positive where a sign is used (`hSpring`), `a ≠ 0`, `N ≠ 0`,
`M₂ < M₁` (`hHeavierA`, the cell's first atom is the heavier one) for the zone-boundary values and
the gap, `Φᵀ = Φ` (`hSymm`) and `Φ` positive semidefinite (`hPSD`) where stated.

**Results.**
* `monatomic_bloch_eigen`: the Bloch wave is an exact solution, `F_n = -M ω² u_n` with
  `ω² = (4C/M) sin²(ka/2)`; `chainBlochWave_periodic`: for `k = 2π j/(N a)` it is `N`-periodic;
  `monatomicOmegaSq_zone_centre`, `_bounds`, `_zone_boundary`: `ω²(0) = 0`,
  `0 ≤ ω² ≤ 4C/M`, `ω²(π/a) = 4C/M`.
* `diatomic_bloch_reduction`: the diatomic forces on a Bloch wave with amplitudes `(A, B)` are
  `-M₁ (D(q)(A,B))₀ e^{iqn}` and `-M₂ (D(q)(A,B))₁ e^{iqn}`; `diatomic_charpoly`:
  `det(D(q) - λ) = λ² - 2C(1/M₁ + 1/M₂) λ + 4C² sin²(q/2)/(M₁ M₂)`;
  `diatomic_branches_are_eigenvalues` and `diatomic_eigenvalue_is_branch`: the eigenvalues of
  `D(q)` are exactly `ω²_ac(q)` and `ω²_opt(q)`.
* `diatomic_zone_centre`: `ω²_ac(0) = 0`, `ω²_opt(0) = 2C(1/M₁ + 1/M₂)`;
  `diatomic_uniform_translation_zero_mode`: `D(0) (1, 1) = 0`; `acousticOmegaSq_nonneg`.
* `diatomic_zone_boundary`: for `M₂ < M₁`, `ω²_ac(π) = 2C/M₁` and `ω²_opt(π) = 2C/M₂`;
  `diatomic_gap`: for every `q`, `ω²_ac(q) ≤ 2C/M₁ < 2C/M₂ ≤ ω²_opt(q)` (a band gap in `ω²`).
* `acoustic_sum_rule_zero_mode`: zero row sums `Σ_j Φ_ij = 0` give `Φ 1 = 0` (the uniform
  translation is a zero-frequency mode; symmetry and positivity are not needed for this
  direction); `translation_invariant_energy_iff`: for symmetric `Φ`, `E(u + c 1) = E(u)` for all
  `u, c` iff all row sums vanish; `posSemidef_zero_mode_iff`: for positive semidefinite `Φ`,
  `Φ 1 = 0` iff the total sum `Σ_ij Φ_ij` vanishes.

**Not covered here.** The completeness of the `N` Bloch modes of the finite chain (the
block-diagonalization itself is SS-04, which these proofs do not invoke: the Bloch ansatz is
inserted directly), the mass-symmetrized Hermitian form of `D(q)`, longer-range force constants,
three-dimensional lattices and polarization vectors, the acoustic sum rule for the full
`3N × 3N` Cartesian force-constant tensor (rotational sum rules included), phonon density of
states and quantization (phonons), anharmonicity. Frequencies are handled as `ω²`; the square
root `ω` and group velocities are not.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidState/HarmonicChain.lean` under the same names. Catalogue id
SS-30 (partial coverage of SS-29).
-/

namespace Coelestis.SolidState

open Matrix

/-! ### Bloch waves on the chain -/

/-- Bloch plane wave `exp(i q n)` on the cell index `n ∈ ℤ`; `q = k a` is the phase advance per
cell (wave number `k`, lattice spacing `a`). -/
noncomputable def chainBlochWave (q : ℝ) (n : ℤ) : ℂ :=
  Complex.exp ((q : ℂ) * (n : ℂ) * Complex.I)

/-! ### Monatomic chain -/

/-- Harmonic nearest-neighbour force `C (u_{n+1} - 2 u_n + u_{n-1})` on atom `n` of the monatomic
chain with spring constant `C` and displacements `u`. -/
noncomputable def monatomicForce (C : ℝ) (u : ℤ → ℂ) (n : ℤ) : ℂ :=
  (C : ℂ) * (u (n + 1) - 2 * u n + u (n - 1))

/-- Monatomic dispersion `ω²(k) = (4C/M) sin²(ka/2)`. -/
noncomputable def monatomicOmegaSq (C M k a : ℝ) : ℝ :=
  4 * C / M * Real.sin (k * a / 2) ^ 2

theorem monatomic_bloch_eigen (C M k a : ℝ) (hMass : M ≠ 0) (n : ℤ) :
    monatomicForce C (chainBlochWave (k * a)) n =
      -(M : ℂ) * (monatomicOmegaSq C M k a : ℂ) * chainBlochWave (k * a) n := by
  sorry

theorem chainBlochWave_neighbour_sum (q : ℝ) :
    chainBlochWave q 1 + chainBlochWave q (-1) - 2 = -(4 * ((Real.sin (q / 2) : ℝ) : ℂ) ^ 2) := by
  sorry

theorem chainBlochWave_periodic (N : ℕ) (j : ℤ) (a : ℝ) (hSpacing : a ≠ 0) (hCells : N ≠ 0)
    (n : ℤ) :
    chainBlochWave (2 * Real.pi * j / (N * a) * a) (n + N) =
      chainBlochWave (2 * Real.pi * j / (N * a) * a) n := by
  sorry

theorem monatomicOmegaSq_zone_centre (C M a : ℝ) : monatomicOmegaSq C M 0 a = 0 := by
  sorry

theorem monatomicOmegaSq_bounds (C M k a : ℝ) (hSpring : 0 ≤ C) (hMass : 0 < M) :
    0 ≤ monatomicOmegaSq C M k a ∧ monatomicOmegaSq C M k a ≤ 4 * C / M := by
  sorry

theorem monatomicOmegaSq_zone_boundary (C M a : ℝ) (hSpacing : a ≠ 0) :
    monatomicOmegaSq C M (Real.pi / a) a = 4 * C / M := by
  sorry

/-! ### Diatomic chain -/

/-- Force `C (v_n + v_{n-1} - 2 u_n)` on the atom of mass `M₁` in cell `n`. -/
noncomputable def diatomicForceA (C : ℝ) (u v : ℤ → ℂ) (n : ℤ) : ℂ :=
  (C : ℂ) * (v n + v (n - 1) - 2 * u n)

/-- Force `C (u_{n+1} + u_n - 2 v_n)` on the atom of mass `M₂` in cell `n`. -/
noncomputable def diatomicForceB (C : ℝ) (u v : ℤ → ℂ) (n : ℤ) : ℂ :=
  (C : ℂ) * (u (n + 1) + u n - 2 * v n)

/-- Bloch dynamical matrix of the diatomic chain at phase `q = k a`. -/
noncomputable def diatomicDynMatrix (C M₁ M₂ q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![2 * (C : ℂ) / M₁, -((C : ℂ) * (1 + chainBlochWave q (-1))) / M₁;
     -((C : ℂ) * (1 + chainBlochWave q 1)) / M₂, 2 * (C : ℂ) / M₂]

/-- Discriminant `(1/M₁ + 1/M₂)² - 4 sin²(q/2) / (M₁ M₂)`. -/
noncomputable def diatomicDiscriminant (M₁ M₂ q : ℝ) : ℝ :=
  (1 / M₁ + 1 / M₂) ^ 2 - 4 * Real.sin (q / 2) ^ 2 / (M₁ * M₂)

/-- Acoustic branch `ω²_ac(q) = C(1/M₁ + 1/M₂) - C √Δ(q)`. -/
noncomputable def acousticOmegaSq (C M₁ M₂ q : ℝ) : ℝ :=
  C * (1 / M₁ + 1 / M₂) - C * Real.sqrt (diatomicDiscriminant M₁ M₂ q)

/-- Optical branch `ω²_opt(q) = C(1/M₁ + 1/M₂) + C √Δ(q)`. -/
noncomputable def opticalOmegaSq (C M₁ M₂ q : ℝ) : ℝ :=
  C * (1 / M₁ + 1 / M₂) + C * Real.sqrt (diatomicDiscriminant M₁ M₂ q)

theorem diatomicDynMatrix_mulVec (C M₁ M₂ q : ℝ) (x : Fin 2 → ℂ) :
    diatomicDynMatrix C M₁ M₂ q *ᵥ x =
      ![2 * (C : ℂ) / M₁ * x 0 + -((C : ℂ) * (1 + chainBlochWave q (-1))) / M₁ * x 1,
        -((C : ℂ) * (1 + chainBlochWave q 1)) / M₂ * x 0 + 2 * (C : ℂ) / M₂ * x 1] := by
  sorry

theorem diatomic_bloch_reduction (C M₁ M₂ q : ℝ) (hMassA : M₁ ≠ 0) (hMassB : M₂ ≠ 0)
    (A B : ℂ) (n : ℤ) :
    diatomicForceA C (fun m => A * chainBlochWave q m) (fun m => B * chainBlochWave q m) n =
        -(M₁ : ℂ) * (diatomicDynMatrix C M₁ M₂ q *ᵥ ![A, B]) 0 * chainBlochWave q n ∧
      diatomicForceB C (fun m => A * chainBlochWave q m) (fun m => B * chainBlochWave q m) n =
        -(M₂ : ℂ) * (diatomicDynMatrix C M₁ M₂ q *ᵥ ![A, B]) 1 * chainBlochWave q n := by
  sorry

theorem diatomic_charpoly (C M₁ M₂ q : ℝ) (lam : ℂ) :
    (diatomicDynMatrix C M₁ M₂ q - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      lam ^ 2 - 2 * (C : ℂ) * (1 / (M₁ : ℂ) + 1 / (M₂ : ℂ)) * lam +
        4 * (C : ℂ) ^ 2 * ((Real.sin (q / 2) : ℝ) : ℂ) ^ 2 / ((M₁ : ℂ) * M₂) := by
  sorry

theorem diatomic_branches_are_eigenvalues (C M₁ M₂ q : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    (∃ x : Fin 2 → ℂ, x ≠ 0 ∧
        diatomicDynMatrix C M₁ M₂ q *ᵥ x = (acousticOmegaSq C M₁ M₂ q : ℂ) • x) ∧
      (∃ x : Fin 2 → ℂ, x ≠ 0 ∧
        diatomicDynMatrix C M₁ M₂ q *ᵥ x = (opticalOmegaSq C M₁ M₂ q : ℂ) • x) := by
  sorry

theorem diatomic_eigenvalue_is_branch (C M₁ M₂ q : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂)
    (lam : ℂ) (x : Fin 2 → ℂ) (hNonzero : x ≠ 0)
    (hEigen : diatomicDynMatrix C M₁ M₂ q *ᵥ x = lam • x) :
    lam = (acousticOmegaSq C M₁ M₂ q : ℂ) ∨ lam = (opticalOmegaSq C M₁ M₂ q : ℂ) := by
  sorry

theorem diatomic_zone_centre (C M₁ M₂ : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    acousticOmegaSq C M₁ M₂ 0 = 0 ∧ opticalOmegaSq C M₁ M₂ 0 = 2 * C * (1 / M₁ + 1 / M₂) := by
  sorry

theorem diatomic_uniform_translation_zero_mode (C M₁ M₂ : ℝ) :
    diatomicDynMatrix C M₁ M₂ 0 *ᵥ ![1, 1] = 0 := by
  sorry

theorem diatomic_zone_boundary (C M₁ M₂ : ℝ) (hMassB : 0 < M₂) (hHeavierA : M₂ < M₁) :
    acousticOmegaSq C M₁ M₂ Real.pi = 2 * C / M₁ ∧
      opticalOmegaSq C M₁ M₂ Real.pi = 2 * C / M₂ := by
  sorry

theorem diatomic_gap (C M₁ M₂ : ℝ) (hSpring : 0 < C) (hMassB : 0 < M₂) (hHeavierA : M₂ < M₁)
    (q : ℝ) :
    acousticOmegaSq C M₁ M₂ q ≤ 2 * C / M₁ ∧ 2 * C / M₁ < 2 * C / M₂ ∧
      2 * C / M₂ ≤ opticalOmegaSq C M₁ M₂ q := by
  sorry

theorem acousticOmegaSq_nonneg (C M₁ M₂ q : ℝ) (hSpring : 0 ≤ C) (hMassA : 0 < M₁)
    (hMassB : 0 < M₂) : 0 ≤ acousticOmegaSq C M₁ M₂ q := by
  sorry

/-! ### Acoustic sum rule for a general force-constant matrix -/

/-- Formalization result · Bloch phase multiplies under addition of lattice indices. -/
theorem chainBlochWave_add (q : ℝ) (n m : ℤ) :
    chainBlochWave q (n + m) = chainBlochWave q n * chainBlochWave q m := by
  sorry

/-- Proof auxiliary · Zero-phase Bloch wave is constant one. -/
theorem chainBlochWave_zero_phase (n : ℤ) : chainBlochWave 0 n = 1 := by
  sorry

/-- Proof auxiliary · Adjacent forward and backward Bloch phases are reciprocal. -/
theorem chainBlochWave_one_mul_neg_one (q : ℝ) :
    chainBlochWave q 1 * chainBlochWave q (-1) = 1 := by
  sorry

/-- Formalization result · Diatomic chain discriminant bound for positive masses. -/
theorem diatomicDiscriminant_lower (M₁ M₂ q : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) :
    (1 / M₁ - 1 / M₂) ^ 2 ≤ diatomicDiscriminant M₁ M₂ q := by
  sorry

/-- Factorization of the diatomic characteristic polynomial at the two branches. -/
theorem diatomic_charpoly_factor (C M₁ M₂ q : ℝ) (hMassA : 0 < M₁) (hMassB : 0 < M₂) (lam : ℂ) :
    lam ^ 2 - 2 * (C : ℂ) * (1 / (M₁ : ℂ) + 1 / (M₂ : ℂ)) * lam +
        4 * (C : ℂ) ^ 2 * ((Real.sin (q / 2) : ℝ) : ℂ) ^ 2 / ((M₁ : ℂ) * M₂) =
      (lam - (acousticOmegaSq C M₁ M₂ q : ℂ)) * (lam - (opticalOmegaSq C M₁ M₂ q : ℂ)) := by
  sorry

/-- Formalization result · Singular shifted two-by-two matrix has a nonzero eigenvector. -/
theorem exists_eigenvector_of_det_eq_zero (D : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ)
    (hDet : (D - lam • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0) :
    ∃ x : Fin 2 → ℂ, x ≠ 0 ∧ D *ᵥ x = lam • x := by
  sorry

section SumRule

variable {ι : Type*} [Fintype ι]

/-- Uniform translation: every degree of freedom displaced by one unit. -/
noncomputable def uniformTranslation (ι : Type*) : ι → ℝ := fun _ => 1

/-- Harmonic potential energy `E(u) = ½ uᵀ Φ u` of the force-constant matrix `Φ`. -/
noncomputable def harmonicEnergy (Φ : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  (u ⬝ᵥ (Φ *ᵥ u)) / 2

theorem acoustic_sum_rule_zero_mode (Φ : Matrix ι ι ℝ) (hRowSum : ∀ i, ∑ j, Φ i j = 0) :
    Φ *ᵥ uniformTranslation ι = 0 := by
  sorry

theorem translation_invariant_energy_iff (Φ : Matrix ι ι ℝ) (hSymm : Φᵀ = Φ) :
    (∀ (u : ι → ℝ) (c : ℝ),
        harmonicEnergy Φ (u + c • uniformTranslation ι) = harmonicEnergy Φ u) ↔
      ∀ i, ∑ j, Φ i j = 0 := by
  sorry

theorem posSemidef_zero_mode_iff (Φ : Matrix ι ι ℝ) (hPSD : Φ.PosSemidef) :
    Φ *ᵥ uniformTranslation ι = 0 ↔ ∑ i, ∑ j, Φ i j = 0 := by
  sorry

/-- Proof auxiliary · Force matrix times uniform translation gives row sums. -/
theorem mulVec_uniform_apply (Φ : Matrix ι ι ℝ) (i : ι) :
    (Φ *ᵥ uniformTranslation ι) i = ∑ j, Φ i j := by
  sorry

/-- Change in harmonic energy under uniform translation. -/
theorem harmonicEnergy_translate (Φ : Matrix ι ι ℝ) (hSymm : Φᵀ = Φ) (u : ι → ℝ) (c : ℝ) :
    harmonicEnergy Φ (u + c • uniformTranslation ι) =
      harmonicEnergy Φ u + c * ((Φ *ᵥ uniformTranslation ι) ⬝ᵥ u) +
        c ^ 2 / 2 * (uniformTranslation ι ⬝ᵥ (Φ *ᵥ uniformTranslation ι)) := by
  sorry

end SumRule

end Coelestis.SolidState
