import Coelestis.SolidState.HarmonicChain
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

private lemma blochPhase_add (θ : Fin d → ℝ) (R S : Fin d → ℤ) :
    blochPhase θ (R + S) = blochPhase θ R + blochPhase θ S := by
  simp only [blochPhase, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

private lemma blochPhase_neg (θ : Fin d → ℝ) (R : Fin d → ℤ) :
    blochPhase θ (-R) = -blochPhase θ R := by
  simp only [blochPhase, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib]

private lemma blochPhase_zero_left (R : Fin d → ℤ) : blochPhase (0 : Fin d → ℝ) R = 0 := by
  simp [blochPhase]

private lemma blochPhase_zero_right (θ : Fin d → ℝ) : blochPhase θ (0 : Fin d → ℤ) = 0 := by
  simp [blochPhase]

omit [Fintype κ] in
theorem dynamicalMatrix_isHermitian (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (M : κ → ℝ) (hSymm : ∀ R a b, Φ R a b = Φ (-R) b a) (θ : Fin d → ℝ) :
    (dynamicalMatrix Φ M θ).IsHermitian := by
  have hSupp : ∀ R, -R ∈ Φ.support ↔ R ∈ Φ.support := by
    intro R
    simp only [Finsupp.mem_support_iff, ne_eq]
    constructor
    · intro h h'
      apply h
      ext a b
      rw [hSymm (-R) a b, neg_neg, h']
      rfl
    · intro h h'
      apply h
      ext a b
      rw [hSymm R a b, h']
      rfl
  have hsum : ∀ a b : κ × Fin n,
      ∑ R ∈ Φ.support, (Φ R b a : ℂ) * exp ((blochPhase θ R : ℂ) * -I) =
        ∑ R ∈ Φ.support, (Φ R a b : ℂ) * exp ((blochPhase θ R : ℂ) * I) := by
    intro a b
    refine Finset.sum_nbij' (fun R => -R) (fun R => -R) ?_ ?_ ?_ ?_ ?_
    · intro R hR
      simpa using (hSupp R).2 hR
    · intro R hR
      simpa using (hSupp R).2 hR
    · intro R _
      simp
    · intro R _
      simp
    · intro R _
      rw [hSymm R b a, blochPhase_neg]
      push_cast
      ring_nf
  ext a b
  rw [conjTranspose_apply]
  change star ((∑ R ∈ Φ.support, (Φ R b a : ℂ) * exp ((blochPhase θ R : ℂ) * I)) /
      (Real.sqrt (M b.1 * M a.1) : ℂ)) =
    (∑ R ∈ Φ.support, (Φ R a b : ℂ) * exp ((blochPhase θ R : ℂ) * I)) /
      (Real.sqrt (M a.1 * M b.1) : ℂ)
  rw [RCLike.star_def, map_div₀, map_sum, conj_ofReal, mul_comm (M b.1) (M a.1)]
  simp only [map_mul, conj_ofReal, ← exp_conj, conj_I]
  rw [hsum a b]

open ComplexOrder in
theorem dynamicalMatrix_eigenvalue_real (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (M : κ → ℝ) (hSymm : ∀ R a b, Φ R a b = Φ (-R) b a) (θ : Fin d → ℝ) (μ : ℂ)
    (e : κ × Fin n → ℂ) (hNonzero : e ≠ 0) (hEig : dynamicalMatrix Φ M θ *ᵥ e = μ • e) :
    μ.im = 0 := by
  set D := dynamicalMatrix Φ M θ
  have hH : Dᴴ = D := dynamicalMatrix_isHermitian Φ M hSymm θ
  have hs : star (star e ⬝ᵥ (D *ᵥ e)) = star e ⬝ᵥ (D *ᵥ e) := by
    rw [← star_dotProduct, star_mulVec, hH, dotProduct_mulVec]
  have hn : star (star e ⬝ᵥ e) = star e ⬝ᵥ e := by
    rw [← star_dotProduct]
  have hn0 : star e ⬝ᵥ e ≠ 0 := by
    rwa [Ne, dotProduct_star_self_eq_zero]
  rw [hEig, dotProduct_smul, smul_eq_mul, star_mul', hn] at hs
  have hconj : star μ = μ := mul_right_cancel₀ hn0 hs
  have := congrArg Complex.im hconj
  simp only [RCLike.star_def, conj_im] at this
  linarith

omit [Fintype κ] in
private lemma blochMode_hasDerivAt (M : κ → ℝ) (θ : Fin d → ℝ) (ω : ℝ) (e : κ × Fin n → ℂ)
    (l : Fin d → ℤ) (a : κ × Fin n) (t : ℝ) :
    HasDerivAt (fun s => blochMode M θ ω e s l a)
      (-(ω : ℂ) * I * blochMode M θ ω e t l a) t := by
  have h : HasDerivAt (fun s : ℝ => exp (-(ω : ℂ) * I * s))
      (exp (-(ω : ℂ) * I * t) * (-(ω : ℂ) * I)) t := by
    have h0 : HasDerivAt (fun z : ℂ => -(ω : ℂ) * I * z) (-(ω : ℂ) * I) (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul (-(ω : ℂ) * I)
    exact h0.cexp.comp_ofReal
  have h2 := h.const_mul (e a / (Real.sqrt (M a.1) : ℂ) * exp ((blochPhase θ l : ℂ) * I))
  refine h2.congr_deriv ?_
  unfold blochMode
  ring

omit [Fintype κ] in
private lemma blochMode_accel (M : κ → ℝ) (θ : Fin d → ℝ) (ω : ℝ) (e : κ × Fin n → ℂ)
    (l : Fin d → ℤ) (a : κ × Fin n) (t : ℝ) :
    deriv (deriv fun s => blochMode M θ ω e s l a) t =
      -(ω : ℂ) ^ 2 * blochMode M θ ω e t l a := by
  have h1 : deriv (fun s => blochMode M θ ω e s l a) =
      fun s => -(ω : ℂ) * I * blochMode M θ ω e s l a := by
    funext s
    exact (blochMode_hasDerivAt M θ ω e l a s).deriv
  rw [h1, ((blochMode_hasDerivAt M θ ω e l a t).const_mul (-(ω : ℂ) * I)).deriv]
  have hI : I * I = -1 := I_mul_I
  linear_combination ((ω : ℂ) ^ 2 * blochMode M θ ω e t l a) * hI

private lemma lattice_sum_eq (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (M : κ → ℝ) (hMass : ∀ k, 0 < M k) (θ : Fin d → ℝ) (e : κ × Fin n → ℂ)
    (a : κ × Fin n) :
    ∑ R ∈ Φ.support, ∑ b, (Φ R a b : ℂ) *
        (e b / (Real.sqrt (M b.1) : ℂ) * exp ((blochPhase θ R : ℂ) * I)) =
      (Real.sqrt (M a.1) : ℂ) * (dynamicalMatrix Φ M θ *ᵥ e) a := by
  have hsa : (Real.sqrt (M a.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hMass a.1)).ne'
  simp only [mulVec, dotProduct, dynamicalMatrix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsb : (Real.sqrt (M b.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hMass b.1)).ne'
  have hL : ∑ R ∈ Φ.support, (Φ R a b : ℂ) *
        (e b / (Real.sqrt (M b.1) : ℂ) * exp ((blochPhase θ R : ℂ) * I)) =
      (∑ R ∈ Φ.support, (Φ R a b : ℂ) * exp ((blochPhase θ R : ℂ) * I)) *
        (e b / (Real.sqrt (M b.1) : ℂ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun R _ => ?_
    ring
  rw [hL, Real.sqrt_mul (hMass a.1).le, ofReal_mul]
  generalize (∑ R ∈ Φ.support, (Φ R a b : ℂ) * exp ((blochPhase θ R : ℂ) * I)) = S
  field_simp

private lemma latticeForce_blochMode (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (M : κ → ℝ) (hMass : ∀ k, 0 < M k) (θ : Fin d → ℝ) (ω : ℝ) (e : κ × Fin n → ℂ)
    (t : ℝ) (l : Fin d → ℤ) (a : κ × Fin n) :
    latticeForce Φ (blochMode M θ ω e t) l a =
      -(exp ((blochPhase θ l : ℂ) * I) * exp (-(ω : ℂ) * I * t)) *
        ((Real.sqrt (M a.1) : ℂ) * (dynamicalMatrix Φ M θ *ᵥ e) a) := by
  rw [← lattice_sum_eq Φ M hMass θ e a, latticeForce, neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [blochMode, blochPhase_add]
  push_cast
  rw [add_mul, exp_add]
  ring

theorem bloch_mode_solves_iff (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ)
    (M : κ → ℝ) (hMass : ∀ k, 0 < M k) (θ : Fin d → ℝ) (ω : ℝ) (e : κ × Fin n → ℂ) :
    (∀ (t : ℝ) (l : Fin d → ℤ) (a : κ × Fin n),
        (M a.1 : ℂ) * deriv (deriv fun s => blochMode M θ ω e s l a) t =
          latticeForce Φ (blochMode M θ ω e t) l a) ↔
      dynamicalMatrix Φ M θ *ᵥ e = ((ω : ℂ) ^ 2) • e := by
  have key : ∀ (t : ℝ) (l : Fin d → ℤ) (a : κ × Fin n), (M a.1 : ℂ) * deriv (deriv fun s => blochMode M θ ω e s l a) t -
      latticeForce Φ (blochMode M θ ω e t) l a =
        -(exp ((blochPhase θ l : ℂ) * I) * exp (-(ω : ℂ) * I * t) *
          (Real.sqrt (M a.1) : ℂ)) * ((ω : ℂ) ^ 2 * e a - (dynamicalMatrix Φ M θ *ᵥ e) a) := by
    intro t l a
    have hs : (Real.sqrt (M a.1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hMass a.1)).ne'
    have hM : (M a.1 : ℂ) = (Real.sqrt (M a.1) : ℂ) * (Real.sqrt (M a.1) : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt (hMass a.1).le]
    rw [blochMode_accel, latticeForce_blochMode Φ M hMass, hM]
    simp only [blochMode]
    field_simp
    ring
  have hfac : ∀ (t : ℝ) (l : Fin d → ℤ) (a : κ × Fin n), exp ((blochPhase θ l : ℂ) * I) * exp (-(ω : ℂ) * I * t) *
      (Real.sqrt (M a.1) : ℂ) ≠ 0 := by
    intro t l a
    refine mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) ?_
    exact_mod_cast (Real.sqrt_pos.mpr (hMass a.1)).ne'
  constructor
  · intro h
    funext a
    have h0 := key 0 0 a
    rw [h 0 0 a, sub_self, eq_comm, mul_eq_zero, neg_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact absurd h0 (hfac 0 0 a)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact (sub_eq_zero.mp h0).symm
  · intro h t l a
    have hk := key t l a
    have ha : (ω : ℂ) ^ 2 * e a - (dynamicalMatrix Φ M θ *ᵥ e) a = 0 := by
      rw [h]
      simp
    rw [ha, mul_zero] at hk
    exact sub_eq_zero.mp hk

private lemma dynamicalMatrix_zero_rigidTranslation
    (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ) (M : κ → ℝ)
    (hMass : ∀ k, 0 < M k) (γ : Fin n) (a : κ × Fin n) :
    (dynamicalMatrix Φ M 0 *ᵥ rigidTranslation M γ) a =
      ((∑ R ∈ Φ.support, ∑ k, Φ R a (k, γ) : ℝ) : ℂ) / (Real.sqrt (M a.1) : ℂ) := by
  have hsa : (Real.sqrt (M a.1) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hMass a.1)).ne'
  simp only [mulVec, dotProduct, dynamicalMatrix, rigidTranslation, blochPhase_zero_left,
    ofReal_zero, zero_mul, exp_zero, mul_one, Fintype.sum_prod_type, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsk : (Real.sqrt (M k) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (hMass k)).ne'
  rw [Real.sqrt_mul (hMass a.1).le]
  push_cast
  field_simp

theorem acoustic_sum_rule_iff_translation_zero_modes
    (Φ : (Fin d → ℤ) →₀ Matrix (κ × Fin n) (κ × Fin n) ℝ) (M : κ → ℝ)
    (hMass : ∀ k, 0 < M k) :
    (∀ (a : κ × Fin n) (β : Fin n), ∑ R ∈ Φ.support, ∑ k, Φ R a (k, β) = 0) ↔
      ∀ γ : Fin n, dynamicalMatrix Φ M 0 *ᵥ rigidTranslation M γ = 0 := by
  constructor
  · intro h γ
    funext a
    rw [dynamicalMatrix_zero_rigidTranslation Φ M hMass, h a γ]
    simp
  · intro h a β
    have h1 := congrFun (h β) a
    rw [dynamicalMatrix_zero_rigidTranslation Φ M hMass] at h1
    have hsa : (Real.sqrt (M a.1) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (hMass a.1)).ne'
    simp only [Pi.zero_apply, div_eq_zero_iff, hsa, or_false, ofReal_eq_zero] at h1
    exact h1

/-- The primitive lattice vector `n = 1` of the chain. -/
def monatomicChainStep : Fin 1 → ℤ := fun _ => 1

/-- Nearest-neighbour force constants of the monatomic chain:
`Φ(0) = 2C`, `Φ(1) = Φ(-1) = -C`. -/
noncomputable def chainΦ (C : ℝ) : (Fin 1 → ℤ) →₀ Matrix (Unit × Fin 1) (Unit × Fin 1) ℝ :=
  Finsupp.single 0 (Matrix.of fun _ _ => 2 * C) +
    Finsupp.single monatomicChainStep (Matrix.of fun _ _ => -C) +
    Finsupp.single (-monatomicChainStep) (Matrix.of fun _ _ => -C)

private lemma e1_ne_zero : monatomicChainStep ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [monatomicChainStep] at this

private lemma neg_e1_ne_zero : -monatomicChainStep ≠ 0 := neg_ne_zero.mpr e1_ne_zero

private lemma e1_ne_neg_e1 : monatomicChainStep ≠ -monatomicChainStep := by
  intro h
  have := congrFun h 0
  simp [monatomicChainStep] at this

private lemma chainΦ_apply (C : ℝ) (R : Fin 1 → ℤ) (a b : Unit × Fin 1) :
    chainΦ C R a b =
      (if 0 = R then 2 * C else 0) + (if monatomicChainStep = R then -C else 0) +
        (if -monatomicChainStep = R then -C else 0) := by
  simp only [chainΦ, Finsupp.add_apply, Finsupp.single_apply, Matrix.add_apply]
  split_ifs <;> simp [Matrix.of_apply]

private lemma ne_facts : (0 : Fin 1 → ℤ) ≠ monatomicChainStep ∧
    (0 : Fin 1 → ℤ) ≠ -monatomicChainStep ∧ monatomicChainStep ≠ 0 ∧ -monatomicChainStep ≠ 0 ∧
    monatomicChainStep ≠ -monatomicChainStep ∧ -monatomicChainStep ≠ monatomicChainStep :=
  ⟨e1_ne_zero.symm, neg_e1_ne_zero.symm, e1_ne_zero, neg_e1_ne_zero, e1_ne_neg_e1,
    e1_ne_neg_e1.symm⟩

private lemma support_chainΦ (C : ℝ) : (chainΦ C).support ⊆ {0, monatomicChainStep, -monatomicChainStep} := by
  intro R hR
  rw [Finsupp.mem_support_iff] at hR
  simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra hNot
  push Not at hNot
  apply hR
  ext a b
  rw [chainΦ_apply]
  simp [Ne.symm hNot.1, Ne.symm hNot.2.1, Ne.symm hNot.2.2]

/-- Sums over the support of `chainΦ` can be taken over `{0, monatomicChainStep, -monatomicChainStep}`. -/
private lemma sum_chain {β : Type*} [AddCommMonoid β] (C : ℝ) (f : (Fin 1 → ℤ) → β)
    (hf : ∀ R, chainΦ C R = 0 → f R = 0) :
    ∑ R ∈ (chainΦ C).support, f R = f 0 + f monatomicChainStep + f (-monatomicChainStep) := by
  rw [Finset.sum_subset (support_chainΦ C)]
  · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
    · simpa using e1_ne_neg_e1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨e1_ne_zero.symm, neg_e1_ne_zero.symm⟩
  · intro R _ hR
    exact hf R (Finsupp.notMem_support_iff.mp hR)

/-- Witness: the chain force constants satisfy the pair symmetry `Φ(R; a, b) = Φ(-R; b, a)`. -/
lemma chainΦ_symm (C : ℝ) : ∀ R a b, chainΦ C R a b = chainΦ C (-R) b a := by
  intro R a b
  rw [chainΦ_apply, chainΦ_apply]
  have h0 : ((0 : Fin 1 → ℤ) = -R) ↔ (0 = R) := by
    rw [eq_comm, neg_eq_zero, eq_comm]
  have h1 : (monatomicChainStep = -R) ↔ (-monatomicChainStep = R) := by
    exact ⟨fun h => by rw [h, neg_neg], fun h => by rw [← h, neg_neg]⟩
  have h2 : (-monatomicChainStep = -R) ↔ (monatomicChainStep = R) := neg_inj
  simp only [h0, h1, h2]
  ring

/-- Witness: the chain force constants satisfy the Cartesian acoustic sum rule. -/
lemma chainΦ_acoustic (C : ℝ) :
    ∀ (a : Unit × Fin 1) (β : Fin 1), ∑ R ∈ (chainΦ C).support, ∑ k, chainΦ C R a (k, β) = 0 := by
  intro a β
  rw [sum_chain C (fun R => ∑ k, chainΦ C R a (k, β)) (fun R hR => by simp [hR])]
  simp only [Fintype.univ_punit, Finset.sum_singleton, chainΦ_apply]
  simp [ne_facts]
  ring

/-- Known answer: the one-atom nearest-neighbour chain has
`D(q) = (4C/M) sin²(q/2)`, the SS-30 monatomic dispersion with `a = 1`. -/
theorem chain_dynamicalMatrix (C M q : ℝ) (hMass : 0 < M) (a b : Unit × Fin 1) :
    dynamicalMatrix (chainΦ C) (fun _ => M) (fun _ => q) a b =
      (monatomicOmegaSq C M q 1 : ℂ) := by
  have hphase : ∀ R : Fin 1 → ℤ, blochPhase (fun _ => q) R = q * R 0 := by
    intro R
    simp [blochPhase]
  simp only [dynamicalMatrix]
  rw [sum_chain C _ (fun R hR => by simp [hR])]
  simp only [chainΦ_apply, hphase, Real.sqrt_mul_self hMass.le]
  simp [ne_facts, monatomicChainStep]
  have hsin : Real.sin (q / 2) ^ 2 = (1 - Real.cos q) / 2 := by
    have h1 := Real.cos_two_mul (q / 2)
    rw [show 2 * (q / 2) = q by ring] at h1
    linarith [Real.sin_sq_add_cos_sq (q / 2)]
  have hexp : exp ((q : ℂ) * I) + exp (-((q : ℂ) * I)) = 2 * Complex.cos (q : ℂ) := by
    rw [Complex.cos]
    ring_nf
  unfold monatomicOmegaSq
  rw [mul_one, hsin]
  push_cast
  linear_combination (-(C : ℂ) / M) * hexp

end Coelestis.SolidState
