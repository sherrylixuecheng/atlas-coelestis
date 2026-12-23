import CoelestisStatements.SolidState.HarmonicChain
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Field

/-!
# SS-37 · Dynamical matrix of a harmonic crystal and the Cartesian acoustic sum rule

**Theory.** In the harmonic approximation (Born–von Kármán) the atoms of a crystal with a
basis obey `M_κ ü_{lκα} = -Σ_{l'κ'β} Φ(R_{l'} - R_l; κα, κ'β) u_{l'κ'β}`. Inserting a plane
wave `u_{lκα} = M_κ^{-1/2} e_{κα} e^{i q·R_l} e^{-iωt}` reduces this infinite system to the
finite eigenvalue problem `D(q) e = ω² e` for the mass-weighted dynamical matrix
`D(q)_{κα,κ'β} = (M_κ M_κ')^{-1/2} Σ_R Φ(R; κα, κ'β) e^{i q·R}`. Newton's third law in the form
`Φ(R; κα, κ'β) = Φ(-R; κ'β, κα)` makes `D(q)` Hermitian, so `ω²` is real, and the acoustic
sum rule `Σ_{R,κ'} Φ(R; κα, κ'β) = 0` is equivalent to the rigid translations being
zero-frequency modes at `q = 0`.

**Setting.**
* Lattice vectors are `R = Σ_i n_i a_i` with `n ∈ ℤ^d`, written `n : Fin d → ℤ`. A wave vector
  is given by its phases per primitive vector, `θ_i = q·a_i`, so `q·R = Σ_i θ_i n_i`
  (`blochPhase`). The primitive vectors `a_i` themselves never enter.
* Atoms in the cell are indexed by a finite type `κ` with masses `M : κ → ℝ`; Cartesian
  displacement components by `Fin n` (`n` may differ from `d`, e.g. a layer in space).
  A degree of freedom is a pair `(κ, α) : κ × Fin n`.
* Force constants of **finite range**: `Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ`,
  `Φ R (κ, α) (κ', β)` coupling atom `κ` in cell `0` with atom `κ'` in cell `R`. Finite support
  makes every lattice sum finite; the infinite lattice `ℤ^d` is used rather than a periodic
  supercell, so that no wrap-around of the range has to be discussed.
* Displacement fields are complex, `u : (Fin d → ℤ) → κ × Fin n → ℂ`; the force is
  `latticeForce Φ u l (κ, α) = -Σ_R Σ_{κ'β} Φ R (κ, α) (κ', β) u_{l+R, κ'β}`.
* `blochMode M θ ω e t l (κ, α) = e_{κα} M_κ^{-1/2} e^{i q·R_l} e^{-iωt}` and the rigid
  translation along `γ` in mass-weighted coordinates, `rigidTranslation M γ (κ, β) =
  √M_κ δ_{βγ}`.

**Assumptions** (explicit hypotheses): positive masses (`hMass`) for the Bloch reduction and the
sum rule; the pair symmetry `Φ(R; a, b) = Φ(-R; b, a)` (`hSymm`) for hermiticity and real
eigenvalues; `ω` is real.

**Results.**
* `dynamicalMatrix_isHermitian`: under `hSymm`, `D(q)ᴴ = D(q)` for every `q`.
* `dynamicalMatrix_eigenvalue_real`: under `hSymm`, every eigenvalue of `D(q)` is real.
* `bloch_mode_solves_iff`: for positive masses, `blochMode` solves
  `M_κ ü_{lκα} = F_{lκα}` for all `t`, `l`, `(κ, α)` iff `D(q) e = ω² e`.
* `acoustic_sum_rule_iff_translation_zero_modes`: for positive masses, the Cartesian acoustic
  sum rule `Σ_R Σ_{κ'} Φ R (κ, α) (κ', β) = 0` for all `κ, α, β` holds iff
  `D(0) (rigidTranslation M γ) = 0` for every direction `γ`.

**Not covered.** Positive semidefiniteness of `D(q)` from stability of the harmonic energy
(hence `ω² ≥ 0`), the rotational (Born–Huang) sum rules and the invariance conditions for
equilibrium under rotations, the derivation of `Φ` as second derivatives of a potential (the
finite-molecule translational sum rule is in `vendor/openmaterials-ai`, not used here),
completeness of Bloch modes and the periodic supercell, long-range Coulomb (non-analytic)
contributions, quantization and anharmonicity.

Proof sketch: hermiticity reindexes the lattice sum by `R ↦ -R` (the support is symmetric
under `hSymm`); real eigenvalues follow from `star e ⬝ D e` being self-conjugate; the Bloch
reduction factors out `e^{i q·R_l} e^{-iωt}` using `q·(l + R) = q·l + q·R`; the sum rule
evaluates `D(0)` on a rigid translation to `M_κ^{-1/2} Σ_{R,κ'} Φ R (κ, α) (κ', γ)`.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SolidState/LatticeDynamicalMatrix.lean` under the same names.
Generalizes SS-30 (scalar sum rule, chains). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open Matrix Complex

variable {d n : ℕ} {κ : Type*} [Fintype κ]

/-- Bloch phase `q·R = Σ_i θ_i n_i` of the lattice vector `R = Σ_i n_i a_i`, the wave vector
being given by its phases `θ_i = q·a_i` per primitive vector. -/
def blochPhase (θ : Fin d → ℝ) (R : Fin d → ℤ) : ℝ := ∑ i, θ i * (R i : ℝ)

/-- Mass-weighted dynamical matrix
`D(q)_{κα,κ'β} = (M_κ M_κ')^{-1/2} Σ_R Φ(R; κα, κ'β) e^{i q·R}`. -/
noncomputable def dynamicalMatrix (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (M : κ → ℝ) (θ : Fin d → ℝ) : Matrix (κ × Fin n) (κ × Fin n) ℂ :=
  fun a b => (∑ R ∈ Φ.support, (Φ R a b : ℂ) * exp ((blochPhase θ R : ℂ) * I)) /
    (Real.sqrt (M a.1 * M b.1) : ℂ)

/-- Harmonic force on degree of freedom `a` of cell `l`:
`-Σ_R Σ_b Φ(R; a, b) u_{l+R, b}`. -/
noncomputable def latticeForce (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (u : (Fin d → ℤ) → κ × Fin n → ℂ) (l : Fin d → ℤ) (a : κ × Fin n) : ℂ :=
  -∑ R ∈ Φ.support, ∑ b, (Φ R a b : ℂ) * u (l + R) b

/-- Bloch mode `u_{lκα}(t) = M_κ^{-1/2} e_{κα} e^{i q·R_l} e^{-iωt}`. -/
noncomputable def blochMode (M : κ → ℝ) (θ : Fin d → ℝ) (ω : ℝ) (e : κ × Fin n → ℂ) (t : ℝ)
    (l : Fin d → ℤ) (a : κ × Fin n) : ℂ :=
  e a / (Real.sqrt (M a.1) : ℂ) * exp ((blochPhase θ l : ℂ) * I) * exp (-(ω : ℂ) * I * t)

/-- Rigid translation along the Cartesian direction `γ` in mass-weighted coordinates,
`(κ, β) ↦ √M_κ δ_{βγ}`. -/
noncomputable def rigidTranslation (M : κ → ℝ) (γ : Fin n) : κ × Fin n → ℂ :=
  fun b => if b.2 = γ then (Real.sqrt (M b.1) : ℂ) else 0

omit [Fintype κ] in
theorem dynamicalMatrix_isHermitian (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (M : κ → ℝ) (hSymm : ∀ R a b, Φ R a b = Φ (-R) b a) (θ : Fin d → ℝ) :
    (dynamicalMatrix Φ M θ).IsHermitian := by
  sorry

theorem dynamicalMatrix_eigenvalue_real (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (M : κ → ℝ) (hSymm : ∀ R a b, Φ R a b = Φ (-R) b a) (θ : Fin d → ℝ) (μ : ℂ)
    (e : κ × Fin n → ℂ) (hNonzero : e ≠ 0) (hEig : dynamicalMatrix Φ M θ *ᵥ e = μ • e) :
    μ.im = 0 := by
  sorry

theorem bloch_mode_solves_iff (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (M : κ → ℝ) (hMass : ∀ k, 0 < M k) (θ : Fin d → ℝ) (ω : ℝ) (e : κ × Fin n → ℂ) :
    (∀ (t : ℝ) (l : Fin d → ℤ) (a : κ × Fin n),
        (M a.1 : ℂ) * deriv (deriv fun s => blochMode M θ ω e s l a) t =
          latticeForce Φ (blochMode M θ ω e t) l a) ↔
      dynamicalMatrix Φ M θ *ᵥ e = ((ω : ℂ) ^ 2) • e := by
  sorry

theorem acoustic_sum_rule_iff_translation_zero_modes
    (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ) (M : κ → ℝ)
    (hMass : ∀ k, 0 < M k) :
    (∀ (a : κ × Fin n) (β : Fin n), ∑ R ∈ Φ.support, ∑ k, Φ R a (k, β) = 0) ↔
      ∀ γ : Fin n, dynamicalMatrix Φ M 0 *ᵥ rigidTranslation M γ = 0 := by
  sorry

/-- The primitive lattice vector `n = 1` of the chain. -/
def monatomicChainStep : Fin 1 → ℤ := fun _ => 1

/-- Nearest-neighbour force constants of the monatomic chain:
`Φ(0) = 2C`, `Φ(1) = Φ(-1) = -C`. -/
noncomputable def chainΦ (C : ℝ) : (Fin 1 → ℤ) →₀ Matrix (Unit × Fin 1) (Unit × Fin 1) ℝ :=
  Finsupp.single 0 (Matrix.of fun _ _ => 2 * C) +
    Finsupp.single monatomicChainStep (Matrix.of fun _ _ => -C) +
    Finsupp.single (-monatomicChainStep) (Matrix.of fun _ _ => -C)

/-- Witness: the chain force constants satisfy the pair symmetry `Φ(R; a, b) = Φ(-R; b, a)`. -/
lemma chainΦ_symm (C : ℝ) : ∀ R a b, chainΦ C R a b = chainΦ C (-R) b a := by
  sorry

/-- Witness: the chain force constants satisfy the Cartesian acoustic sum rule. -/
lemma chainΦ_acoustic (C : ℝ) :
    ∀ (a : Unit × Fin 1) (β : Fin 1), ∑ R ∈ (chainΦ C).support, ∑ k, chainΦ C R a (k, β) = 0 := by
  sorry

/-- Known answer: the one-atom nearest-neighbour chain has
`D(q) = (4C/M) sin²(q/2)`, the SS-30 monatomic dispersion with `a = 1`. -/
theorem chain_dynamicalMatrix (C M q : ℝ) (hMass : 0 < M) (a b : Unit × Fin 1) :
    dynamicalMatrix (chainΦ C) (fun _ => M) (fun _ => q) a b =
      (monatomicOmegaSq C M q 1 : ℂ) := by
  sorry

end Coelestis.SolidState
