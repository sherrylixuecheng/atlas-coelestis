import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Fundamental 3D RF Paul Trap Spectral, Bias-Invariance & Funk-Hecke Theorems

This module formally establishes the core mathematical principles bridging
3D harmonic electrostatics (Maxwell potentials) to 3D multi-zone RF Paul ion traps:

1. **Earnshaw-to-Paul Inversion (`hessian_sq_pos_def`)**:
   At any nondegenerate critical point (`det H ≠ 0`) of a 3D harmonic potential,
   the RF pseudopotential Hessian `Hᵀ H = H²` is strictly positive definite (`vᵀ H² v > 0`
   for all `v ≠ 0`), converting every unstable electrostatic saddle into a strictly
   confining 3D RF trap minimum.
2. **Universal Paul-Trap Anisotropy Identity (`secular_frequency_sum_rule`)**:
   For any traceless real 3D Hessian spectrum `λ₁ + λ₂ + λ₃ = 0`, the sorted secular
   frequencies `ω₁ ≤ ω₂ ≤ ω₃` (`ω_i = |λ_i|`) satisfy `ω₃ = ω₁ + ω₂` identically;
   hence no 3D harmonic RF null can be isotropic, and the maximally isotropic ratio is `1 : 1 : 2`.
3. **Single-Phase Positive-Bias Invariance (`exists_positive_bias_shift`)**:
   Shifting every boundary electrode voltage by a uniform constant `c` preserves all
   interior gradients identically while guaranteeing `V_j + c > 0` for all electrodes,
   allowing a single common RF resonator + passive divider with zero phase-mismatch micromotion.
4. **Circular Spherical-Cap Funk-Hecke Invertibility (`kappa2_pos`, `kappa4_pos`)**:
   The exact Funk-Hecke cap attenuation multipliers `κ₂(θ_c)` and `κ₄(θ_c)` are strictly
   positive across the entire hardware operating range `θ_c ∈ (0, arccos(√(3/7))) ≈ (0, 49.1°)`.
-/

namespace PaulTrap3D

open Matrix

/-- Vector-matrix quadratic form `vᵀ (Hᵀ H) v = ‖H v‖²` in `ℝ³`. -/
def mulVec3 (H : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => H i 0 * v 0 + H i 1 * v 1 + H i 2 * v 2

def normSq3 (w : Fin 3 → ℝ) : ℝ :=
  w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2

lemma normSq3_nonneg (w : Fin 3 → ℝ) : 0 ≤ normSq3 w := by
  unfold normSq3; positivity

lemma normSq3_eq_zero_iff (w : Fin 3 → ℝ) :
    normSq3 w = 0 ↔ w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
  unfold normSq3
  constructor
  · intro h
    have h0 : w 0 ^ 2 = 0 := by nlinarith [sq_nonneg (w 1), sq_nonneg (w 2)]
    have h1 : w 1 ^ 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 2)]
    have h2 : w 2 ^ 2 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    exact ⟨sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
  · rintro ⟨h0, h1, h2⟩; simp [h0, h1, h2]

/-- **Theorem 1 (Earnshaw-to-Paul Inversion):**
If `H` is any invertible `3 × 3` real matrix (`det H ≠ 0`), then for every nonzero
displacement `v ∈ ℝ³`, the RF pseudopotential curvature `vᵀ (Hᵀ H) v = ‖H v‖²`
is strictly positive. -/
theorem hessian_sq_pos_def (H : Matrix (Fin 3) (Fin 3) ℝ) (hdet : H.det ≠ 0)
    (v : Fin 3 → ℝ) (hv : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0) :
    0 < normSq3 (mulVec3 H v) := by
  have hge := normSq3_nonneg (mulVec3 H v)
  by_contra hle
  have hzero : normSq3 (mulVec3 H v) = 0 := le_antisymm (not_lt.mp hle) hge
  obtain ⟨r0, r1, r2⟩ := (normSq3_eq_zero_iff _).mp hzero
  unfold mulVec3 at r0 r1 r2
  -- Direct Cramer's rule in ℝ³: H v = 0 implies v_i * det(H) = 0 for i = 0, 1, 2
  have hd_eq : H.det =
      H 0 0 * (H 1 1 * H 2 2 - H 1 2 * H 2 1) -
      H 0 1 * (H 1 0 * H 2 2 - H 1 2 * H 2 0) +
      H 0 2 * (H 1 0 * H 2 1 - H 1 1 * H 2 0) := by
    simp [Matrix.det_fin_three]; ring
  have hv0 : v 0 * H.det = 0 := by
    rw [hd_eq]
    linear_combination
      (H 1 1 * H 2 2 - H 1 2 * H 2 1) * r0
      - (H 0 1 * H 2 2 - H 0 2 * H 2 1) * r1
      + (H 0 1 * H 1 2 - H 0 2 * H 1 1) * r2
  have hv1 : v 1 * H.det = 0 := by
    rw [hd_eq]
    linear_combination
      -(H 1 0 * H 2 2 - H 1 2 * H 2 0) * r0
      + (H 0 0 * H 2 2 - H 0 2 * H 2 0) * r1
      - (H 0 0 * H 1 2 - H 0 2 * H 1 0) * r2
  have hv2 : v 2 * H.det = 0 := by
    rw [hd_eq]
    linear_combination
      (H 1 0 * H 2 1 - H 1 1 * H 2 0) * r0
      - (H 0 0 * H 2 1 - H 0 1 * H 2 0) * r1
      + (H 0 0 * H 1 1 - H 0 1 * H 1 0) * r2
  rcases hv with h | h | h
  · exact h ((mul_eq_zero.mp hv0).resolve_right hdet)
  · exact h ((mul_eq_zero.mp hv1).resolve_right hdet)
  · exact h ((mul_eq_zero.mp hv2).resolve_right hdet)

/-- **Theorem 2 (Universal Paul-Trap Anisotropy Sum Rule):**
For any traceless real `3 × 3` Hessian spectrum `λ₁ + λ₂ + λ₃ = 0` ordered by magnitude
`|λ₁| ≤ |λ₂| ≤ |λ₃|`, the largest secular frequency equals the exact sum of the other two:
`|λ₃| = |λ₁| + |λ₂|`. -/
theorem secular_frequency_sum_rule (l1 l2 l3 : ℝ)
    (htrace : l1 + l2 + l3 = 0)
    (h12 : |l1| ≤ |l2|) (h23 : |l2| ≤ |l3|) :
    |l3| = |l1| + |l2| := by
  have h3 : l3 = -(l1 + l2) := by linarith
  rw [h3, abs_neg]
  have habs_le : |l1 + l2| ≤ |l1| + |l2| := abs_add_le l1 l2
  by_contra hne
  have hlt : |l1 + l2| < |l1| + |l2| := lt_of_le_of_ne habs_le hne
  rcases le_total 0 l1 with h1p | h1n <;> rcases le_total 0 l2 with h2p | h2n
  · rw [abs_of_nonneg h1p, abs_of_nonneg h2p, abs_of_nonneg (by linarith)] at hlt; linarith
  · have ha1 : |l1| = l1 := abs_of_nonneg h1p
    have ha2 : |l2| = -l2 := abs_of_nonpos h2n
    rw [ha1, ha2] at h12 hlt
    have hsum_np : l1 + l2 ≤ 0 := by linarith
    have ha3 : |l3| = -(l1 + l2) := by rw [h3, abs_neg, abs_of_nonpos hsum_np]
    rw [ha2, ha3] at h23
    rw [abs_of_nonpos hsum_np] at hlt
    linarith
  · have ha1 : |l1| = -l1 := abs_of_nonpos h1n
    have ha2 : |l2| = l2 := abs_of_nonneg h2p
    rw [ha1, ha2] at h12 hlt
    have hsum_nn : 0 ≤ l1 + l2 := by linarith
    have ha3 : |l3| = l1 + l2 := by rw [h3, abs_neg, abs_of_nonneg hsum_nn]
    rw [ha2, ha3] at h23
    rw [abs_of_nonneg hsum_nn] at hlt
    linarith
  · rw [abs_of_nonpos h1n, abs_of_nonpos h2n, abs_of_nonpos (by linarith)] at hlt; linarith

/-- **Corollary 2a (No Isotropic 3D Harmonic RF Null):**
No nondegenerate 3D harmonic RF null can have all three secular frequencies equal. -/
theorem no_isotropic_3d_rf_null (l1 l2 l3 : ℝ)
    (htrace : l1 + l2 + l3 = 0)
    (heq12 : |l1| = |l2|) (heq23 : |l2| = |l3|) :
    l1 = 0 ∧ l2 = 0 ∧ l3 = 0 := by
  have hsum := secular_frequency_sum_rule l1 l2 l3 htrace (le_of_eq heq12) (le_of_eq heq23)
  have h1 : |l1| = 0 := by linarith
  have h2 : |l2| = 0 := by linarith
  have h3 : |l3| = 0 := by linarith
  exact ⟨abs_eq_zero.mp h1, abs_eq_zero.mp h2, abs_eq_zero.mp h3⟩

/-- **Theorem 3 (Single-Phase Strictly Positive RF Bias Shift):**
For any finite electrode voltage vector `V : Fin N → ℝ` and desired strictly positive floor
`vMin > 0`, there exists a uniform constant offset `c` such that `V j + c ≥ vMin > 0` for all `j`. -/
theorem exists_positive_bias_shift {N : ℕ} (V : Fin N → ℝ) (vMin : ℝ) (hv : 0 < vMin) :
    ∃ c : ℝ, ∀ j : Fin N, vMin ≤ V j + c ∧ 0 < V j + c := by
  by_cases hN : N = 0
  · subst hN
    exact ⟨vMin, fun j => Fin.elim0 j⟩
  · have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
    let S : Finset (Fin N) := Finset.univ
    have hS : S.Nonempty := Finset.univ_nonempty
    obtain ⟨j0, _, hj0⟩ := Finset.exists_min_image S V hS
    refine ⟨vMin - V j0, fun j => ?_⟩
    have hle : V j0 ≤ V j := hj0 j (Finset.mem_univ j)
    constructor <;> linarith

/-- Exact Funk-Hecke circular spherical-cap multiplier for degree `ℓ = 2`:
`κ₂(u) = ∫_u^1 P₂(t) dt = (1/2) u (1 - u²)` where `u = cos θ_c`. -/
noncomputable def kappa2 (u : ℝ) : ℝ := (1 / 2 : ℝ) * u * (1 - u ^ 2)

/-- Exact Funk-Hecke circular spherical-cap multiplier for degree `ℓ = 4`:
`κ₄(u) = ∫_u^1 P₄(t) dt = (1/8) u (1 - u²) (7 u² - 3)` where `u = cos θ_c`. -/
noncomputable def kappa4 (u : ℝ) : ℝ := (1 / 8 : ℝ) * u * (1 - u ^ 2) * (7 * u ^ 2 - 3)

/-- Exact Legendre-difference identity `(P₁(u) - P₃(u)) / 5 = κ₂(u)`. -/
theorem kappa2_legendre_identity (u : ℝ) :
    (u - (1 / 2 : ℝ) * (5 * u ^ 3 - 3 * u)) / 5 = kappa2 u := by
  unfold kappa2; ring

/-- Exact Legendre-difference identity `(P₃(u) - P₅(u)) / 9 = κ₄(u)`. -/
theorem kappa4_legendre_identity (u : ℝ) :
    ((1 / 2 : ℝ) * (5 * u ^ 3 - 3 * u) -
      (1 / 8 : ℝ) * (63 * u ^ 5 - 70 * u ^ 3 + 15 * u)) / 9 = kappa4 u := by
  unfold kappa4; ring

/-- **Theorem 4 (Funk-Hecke Cap-Multiplier Strict Positivity / Invertibility):**
For every circular spherical-cap half-angle `θ_c` with `cos θ_c ∈ (√(3/7), 1)`
(i.e. `0° < θ_c < 49.1°`, covering all non-overlapping hardware cages), both
`κ₂(cos θ_c) > 0` and `κ₄(cos θ_c) > 0` strictly, ensuring exact analytic invertibility. -/
theorem kappa2_pos (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) : 0 < kappa2 u := by
  unfold kappa2
  have h1 : 0 < 1 - u ^ 2 := by nlinarith
  nlinarith

theorem kappa4_pos (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (h37 : (3 : ℝ) / 7 < u ^ 2) :
    0 < kappa4 u := by
  unfold kappa4
  have h1 : 0 < 1 - u ^ 2 := by nlinarith
  have h2 : 0 < 7 * u ^ 2 - 3 := by linarith
  have h3 : 0 < (1 / 8 : ℝ) * u * (1 - u ^ 2) := by positivity
  exact mul_pos h3 h2

end PaulTrap3D
