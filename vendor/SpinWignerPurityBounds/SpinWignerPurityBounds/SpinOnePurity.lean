import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Purity–Negativity Trade-off and Sharp Wigner-Positive Threshold for Spin-1

This module formalizes **Theorem 4** and **Corollaries 4A–4B** of the paper:
- **Exact Spin-1 Cartesian Wigner Representation (`spin1_matrix_wigner_eq`, `spin1_matrix_purity_eq`)**:
  For every trace-one Hermitian operator `ρ` on `ℂ³` with real part `R = Re(ρ)` and dipole
  vector `v_a = Re Tr(ρ J_a)`, the canonical `SU(2)` Stratonovich–Weyl Wigner function is
  `W_ρ(n) = A + B (n · v) - C (nᵀ R n)` with `A = 1/3 + √10/6`, `B = 1/√2`, `C = √10/2`,
  and the purity is `Tr(ρ²) = Tr(R²) + (1/2) ‖v‖²`.
- **Core 3-Point Algebraic Theorem (`spin1_diag_purity_bound`, `spin1_diag_equality_iff`)**:
  Zero-SDP, zero-calculus proof that `m₁ n₀² + m₂ n₁² + m₃ n₂² + (1/√2)(v · n) ≥ 0` on `S²`
  (with `m₁ + m₂ + m₃ = 1`) implies `(1/5) + (2/5)(m₁² + m₂² + m₃²) + (1/2)‖v‖² ≤ 3/4`,
  with equality **if and only if** `m₁ = m₂ = 1/8`, `m₃ = 3/4`, `v₁ = v₂ = 0`, `v₃² = 5/8`.
- **Theorem 4 (`spin1_wigner_bounded_purity_bound`, `spin1_wigner_positive_purity_le_three_quarters`,
  `spin1_pure_state_shallowest_well`, `spin1_depolarized_coherent_attains_bound`)**:
  Full matrix-level theorem (via real symmetric orthogonal diagonalization) establishing
  `Tr(ρ²) - 1/3 ≤ (5/12) (1 - 3 W_min)²` for every trace-one Hermitian `ρ` with `W_ρ ≥ W_min`,
  `P_max^WP(j = 1) = 3/4`, and `min W_|ψ⟩ ≤ 1/3 - 2√10/15 < 0` for all pure spin-1 states,
  uniquely saturated by depolarized spin-1 coherent states.
-/

open Complex Real Matrix Finset BigOperators

noncomputable section

namespace SpinWignerPurityBounds

/-! ### Spin-1 Wigner Constants and Fundamental Algebraic Identities -/

def spin1A : ℝ := 1 / 3 + Real.sqrt 10 / 6
def spin1B : ℝ := 1 / Real.sqrt 2
def spin1C : ℝ := Real.sqrt 10 / 2

lemma sqrt10_sq : (Real.sqrt 10) ^ 2 = 10 := Real.sq_sqrt (by norm_num)
lemma sqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma spin1C_pos : 0 < spin1C := by unfold spin1C; positivity
lemma spin1B_pos : 0 < spin1B := by unfold spin1B; positivity

lemma spin1_trace_const : 3 * spin1A - spin1C = 1 := by
  unfold spin1A spin1C; ring

lemma spin1_purity_const : 3 * spin1A ^ 2 - 2 * spin1A = 1 / 2 := by
  unfold spin1A
  have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  nlinarith

lemma spin1C_sq : spin1C ^ 2 = 5 / 2 := by
  unfold spin1C
  have h10 : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-! ### Core 3-Point Algebraic Proof in Eigencoordinates of `M = A I - C R` -/

/-- The 1D radial inequality on `[0, π/2]` extracted from evaluating `W ≥ 0` on the
unit sphere `S²` in the eigenbasis of `M = diag(m₁, m₂, m₃)`. -/
lemma spin1_vec_bound_of_sphere_nonneg
    {m₁ m₂ m₃ v₁ v₂ v₃ : ℝ} (_hm12 : m₁ ≤ m₂) (hm23 : m₂ ≤ m₃)
    (hW : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      0 ≤ m₁ * n 0 ^ 2 + m₂ * n 1 ^ 2 + m₃ * n 2 ^ 2 +
          (1 / Real.sqrt 2) * (v₁ * n 0 + v₂ * n 1 + v₃ * n 2)) :
    0 ≤ m₁ ∧
    |v₁| ≤ Real.sqrt 2 * m₁ ∧
    Real.sqrt (v₂ ^ 2 + v₃ ^ 2) ≤ Real.sqrt 2 * m₃ ∧
    ∀ c s : ℝ, 0 ≤ c → 0 ≤ s → c ^ 2 + s ^ 2 = 1 →
      |v₁| * c + Real.sqrt (v₂ ^ 2 + v₃ ^ 2) * s ≤
        Real.sqrt 2 * (m₁ + (m₃ - m₁) * s ^ 2) := by
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  -- First evaluate at `n = (±1, 0, 0)`
  have hpos1 := hW ![1, 0, 0] (by norm_num)
  have hneg1 := hW ![-1, 0, 0] (by norm_num)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hpos1 hneg1
  have hm1_nonneg : 0 ≤ m₁ := by linarith
  have hv1_bound : |v₁| ≤ Real.sqrt 2 * m₁ := by
    rw [abs_le]
    have h1 : -v₁ ≤ Real.sqrt 2 * m₁ := by
      have : -(1 / Real.sqrt 2) * v₁ ≤ m₁ := by linarith
      have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hsq2)
      have hcancel : Real.sqrt 2 * (-(1 / Real.sqrt 2) * v₁) = -v₁ := by
        field_simp [ne_of_gt hsq2]
      linarith
    have h2 : v₁ ≤ Real.sqrt 2 * m₁ := by
      have : (1 / Real.sqrt 2) * v₁ ≤ m₁ := by linarith
      have hmul := mul_le_mul_of_nonneg_left this (le_of_lt hsq2)
      have hcancel : Real.sqrt 2 * ((1 / Real.sqrt 2) * v₁) = v₁ := by
        field_simp [ne_of_gt hsq2]
      linarith
    exact ⟨by linarith, h2⟩
  -- General `(c, s)` evaluation with `c ≥ 0`, `s ≥ 0`, `c² + s² = 1`
  have hcs_bound : ∀ c s : ℝ, 0 ≤ c → 0 ≤ s → c ^ 2 + s ^ 2 = 1 →
      |v₁| * c + Real.sqrt (v₂ ^ 2 + v₃ ^ 2) * s ≤
        Real.sqrt 2 * (m₁ + (m₃ - m₁) * s ^ 2) := by
    intro c s hc hs hcs
    let sgn1 : ℝ := if 0 ≤ v₁ then -1 else 1
    have hsgn1_sq : sgn1 ^ 2 = 1 := by dsimp [sgn1]; split_ifs <;> norm_num
    have hsgn1_mul : v₁ * (sgn1 * c) = -(|v₁| * c) := by
      dsimp [sgn1]
      split_ifs with hv
      · rw [abs_of_nonneg hv]; ring
      · rw [abs_of_neg (lt_of_not_ge hv)]; ring
    set b : ℝ := Real.sqrt (v₂ ^ 2 + v₃ ^ 2)
    have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
    have hb_sq : b ^ 2 = v₂ ^ 2 + v₃ ^ 2 := Real.sq_sqrt (by positivity)
    by_cases hb0 : b = 0
    · -- `b = 0`: test vector `n = (sgn1 * c, s, 0)`
      have hn := hW ![sgn1 * c, s, 0] (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [hsgn1_sq, hcs])
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hn
      have hv2_zero : v₂ = 0 := by nlinarith [hb_sq, hb0]
      rw [hv2_zero, hsgn1_mul] at hn
      have hquad : m₁ * (sgn1 * c) ^ 2 + m₂ * s ^ 2 ≤ m₁ + (m₃ - m₁) * s ^ 2 := by
        have h1 : (sgn1 * c) ^ 2 = c ^ 2 := by rw [mul_pow, hsgn1_sq, one_mul]
        rw [h1]
        have h2 : m₂ * s ^ 2 ≤ m₃ * s ^ 2 := mul_le_mul_of_nonneg_right hm23 (sq_nonneg s)
        have h3 : m₁ * c ^ 2 + m₃ * s ^ 2 = m₁ + (m₃ - m₁) * s ^ 2 := by linear_combination m₁ * hcs
        linarith
      have hstep : (1 / Real.sqrt 2) * (|v₁| * c) ≤ m₁ + (m₃ - m₁) * s ^ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hsq2)
      have hcancel : Real.sqrt 2 * ((1 / Real.sqrt 2) * (|v₁| * c)) = |v₁| * c := by
        field_simp [ne_of_gt hsq2]
      rw [hb0, zero_mul, add_zero]; linarith
    · -- `b > 0`: test vector `n = (sgn1 * c, -s * v₂ / b, -s * v₃ / b)`
      have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hb0)
      have hunit : (sgn1 * c) ^ 2 + (-s * v₂ / b) ^ 2 + (-s * v₃ / b) ^ 2 = 1 := by
        have h1 : (sgn1 * c) ^ 2 = c ^ 2 := by rw [mul_pow, hsgn1_sq, one_mul]
        rw [h1]
        field_simp [ne_of_gt hb_pos]
        linear_combination b ^ 2 * hcs + s ^ 2 * hb_sq.symm
      have hn := hW ![sgn1 * c, -s * v₂ / b, -s * v₃ / b] hunit
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hn
      have hlin : v₁ * (sgn1 * c) + v₂ * (-s * v₂ / b) + v₃ * (-s * v₃ / b) =
          -(|v₁| * c + b * s) := by
        rw [hsgn1_mul]
        field_simp [ne_of_gt hb_pos]
        linear_combination s * hb_sq
      rw [hlin] at hn
      have hquad : m₁ * (sgn1 * c) ^ 2 + m₂ * (-s * v₂ / b) ^ 2 + m₃ * (-s * v₃ / b) ^ 2 ≤
          m₁ + (m₃ - m₁) * s ^ 2 := by
        have h1 : (sgn1 * c) ^ 2 = c ^ 2 := by rw [mul_pow, hsgn1_sq, one_mul]
        have h23 : (-s * v₂ / b) ^ 2 + (-s * v₃ / b) ^ 2 = s ^ 2 := by
          field_simp [ne_of_gt hb_pos]; linear_combination s ^ 2 * hb_sq.symm
        have hm23_le : m₂ * (-s * v₂ / b) ^ 2 ≤ m₃ * (-s * v₂ / b) ^ 2 :=
          mul_le_mul_of_nonneg_right hm23 (sq_nonneg _)
        have hcomb : m₁ * c ^ 2 + m₃ * ((-s * v₂ / b) ^ 2 + (-s * v₃ / b) ^ 2) =
            m₁ + (m₃ - m₁) * s ^ 2 := by
          rw [h23]; linear_combination m₁ * hcs
        rw [h1]; linarith
      have hstep : (1 / Real.sqrt 2) * (|v₁| * c + b * s) ≤ m₁ + (m₃ - m₁) * s ^ 2 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (le_of_lt hsq2)
      have hcancel : Real.sqrt 2 * ((1 / Real.sqrt 2) * (|v₁| * c + b * s)) = |v₁| * c + b * s := by
        field_simp [ne_of_gt hsq2]
      linarith
  refine ⟨hm1_nonneg, hv1_bound, ?_, hcs_bound⟩
  -- `(c, s) = (0, 1)` gives `b ≤ √2 * m₃`
  have h01 := hcs_bound 0 1 le_rfl (by norm_num) (by norm_num)
  linarith

/-- **Core 3-Point Algebraic Inequality (Theorem 4 Core)**:
In the eigenbasis of `M = A I - C R`, any ordered `m₁ ≤ m₂ ≤ m₃` summing to `1` and any
`v = (v₁, v₂, v₃)` satisfying `W ≥ 0` on `S²` obeys
`1/5 + (2/5)(m₁² + m₂² + m₃²) + (1/2)(v₁² + v₂² + v₃²) ≤ 3/4`. -/
theorem spin1_diag_purity_bound
    {m₁ m₂ m₃ v₁ v₂ v₃ : ℝ}
    (hm12 : m₁ ≤ m₂) (hm23 : m₂ ≤ m₃) (hsum : m₁ + m₂ + m₃ = 1)
    (hW : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      0 ≤ m₁ * n 0 ^ 2 + m₂ * n 1 ^ 2 + m₃ * n 2 ^ 2 +
          (1 / Real.sqrt 2) * (v₁ * n 0 + v₂ * n 1 + v₃ * n 2)) :
    1 / 5 + (2 / 5) * (m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2) +
      (1 / 2) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) ≤ 3 / 4 := by
  obtain ⟨hm1_nonneg, hv1_bound, hb_bound, hcs⟩ :=
    spin1_vec_bound_of_sphere_nonneg hm12 hm23 hW
  set a : ℝ := |v₁|
  set b : ℝ := Real.sqrt (v₂ ^ 2 + v₃ ^ 2)
  set D : ℝ := m₃ - m₁
  have ha_nonneg : 0 ≤ a := abs_nonneg _
  have ha_sq : a ^ 2 = v₁ ^ 2 := sq_abs _
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hb_sq : b ^ 2 = v₂ ^ 2 + v₃ ^ 2 := Real.sq_sqrt (by positivity)
  have hD_nonneg : 0 ≤ D := by linarith
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- Subcase 0: `m₁ = 0` ⇒ `a = b = 0` ⇒ `P ≤ 3/5 < 3/4`.
  by_cases hm1_zero : m₁ = 0
  · have ha0 : a = 0 := by
      have : a ≤ 0 := by rw [hm1_zero, mul_zero] at hv1_bound; exact hv1_bound
      linarith
    have hb0 : b = 0 := by
      by_contra hbnz
      have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hbnz)
      -- Choose small `s ∈ (0, 1]` with `√2 * D * s < b`
      let s : ℝ := min (1 / 2) (b / (2 * (Real.sqrt 2 * D + 1)))
      have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hb_pos (by positivity))
      have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
      have hs_le_one : s ≤ 1 := by linarith
      let c : ℝ := Real.sqrt (1 - s ^ 2)
      have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
      have hcs_eq : c ^ 2 + s ^ 2 = 1 := by
        rw [Real.sq_sqrt (by nlinarith)]; ring
      have hineq := hcs c s hc_nonneg (le_of_lt hs_pos) hcs_eq
      rw [hm1_zero, ha0, zero_mul, zero_add, zero_add] at hineq
      -- `b * s ≤ √2 * D * s²` ⇒ `b ≤ √2 * D * s`
      have hdiv : b ≤ Real.sqrt 2 * D * s := by nlinarith
      have hs_bound : s ≤ b / (2 * (Real.sqrt 2 * D + 1)) := min_le_right _ _
      have hden_pos : 0 < 2 * (Real.sqrt 2 * D + 1) := by positivity
      have h1 : Real.sqrt 2 * D * s ≤ Real.sqrt 2 * D * (b / (2 * (Real.sqrt 2 * D + 1))) :=
        mul_le_mul_of_nonneg_left hs_bound (by positivity)
      have h2 : Real.sqrt 2 * D * (b / (2 * (Real.sqrt 2 * D + 1))) < b := by
        rw [mul_div_assoc', div_lt_iff₀ hden_pos]
        nlinarith [Real.sqrt_nonneg 2]
      linarith
    -- With `a = 0, b = 0, m₁ = 0`: `m₂ + m₃ = 1, m₂, m₃ ≥ 0 ⇒ m₂² + m₃² ≤ 1 ⇒ P ≤ 3/5 ≤ 3/4`
    have hm2_nonneg : 0 ≤ m₂ := by linarith
    have hm3_nonneg : 0 ≤ m₃ := by linarith
    nlinarith [ha_sq, hb_sq, ha0, hb0]
  · have hm1_pos : 0 < m₁ := lt_of_le_of_ne hm1_nonneg (Ne.symm hm1_zero)
    -- Split on Case 1 (`16 * m₁ ≤ 15 * D`) vs Case 2 (`15 * D < 16 * m₁`).
    by_cases hcase : 16 * m₁ ≤ 15 * D
    · -- **Case 1**: `16 m₁ ≤ 15 D` (so `m₁ < D`, hence `s* = √(m₁ / D) ∈ (0, 1)`!)
      have hD_pos : 0 < D := by linarith
      have hm1_lt_D : m₁ < D := by linarith
      let s : ℝ := Real.sqrt (m₁ / D)
      let c : ℝ := Real.sqrt (1 - m₁ / D)
      have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
      have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
      have hs_sq : s ^ 2 = m₁ / D := Real.sq_sqrt (div_nonneg (le_of_lt hm1_pos) (le_of_lt hD_pos))
      have hc_sq : c ^ 2 = 1 - m₁ / D := Real.sq_sqrt (by
        rw [sub_nonneg, div_le_one hD_pos]; exact le_of_lt hm1_lt_D)
      have hcs_eq : c ^ 2 + s ^ 2 = 1 := by linarith
      have hineq := hcs c s hc_nonneg hs_nonneg hcs_eq
      have hrhs_simp : m₁ + D * s ^ 2 = 2 * m₁ := by
        rw [hs_sq, mul_div_cancel₀ _ (ne_of_gt hD_pos)]; ring
      rw [hrhs_simp] at hineq
      -- `a c + b s ≤ 2 √2 m₁` ⇒ `b s ≤ 2 √2 m₁ - a c` (with RHS ≥ 0 since `a ≤ √2 m₁` and `c ≤ 1`).
      have hc_le_one : c ≤ 1 := by
        have : c ^ 2 ≤ 1 ^ 2 := by
          have : 0 ≤ m₁ / D := div_nonneg (le_of_lt hm1_pos) (le_of_lt hD_pos)
          linarith only [hc_sq, this]
        exact (sq_le_sq₀ hc_nonneg (by norm_num)).mp this
      have hrhs_nonneg : 0 ≤ 2 * Real.sqrt 2 * m₁ - a * c := by
        have h1 : a * c ≤ a * 1 := mul_le_mul_of_nonneg_left hc_le_one ha_nonneg
        have hsq_pos : 0 < Real.sqrt 2 * m₁ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hm1_pos
        linarith only [hv1_bound, h1, hsq_pos]
      have hbs_le : b * s ≤ 2 * Real.sqrt 2 * m₁ - a * c := by linarith only [hineq]
      have hbs_sq : (b * s) ^ 2 ≤ (2 * Real.sqrt 2 * m₁ - a * c) ^ 2 :=
        (sq_le_sq₀ (mul_nonneg hb_nonneg hs_nonneg) hrhs_nonneg).mpr hbs_le
      -- Multiply by `D / m₁ > 0` to get `b² ≤ 8 m₁ D - 4 √2 a √(D(D - m₁)) + a² (D - m₁)/m₁`!
      have hkey : a ^ 2 + b ^ 2 ≤ 8 * m₁ * D := by
        have hstep1 : b ^ 2 * (m₁ / D) ≤
            8 * m₁ ^ 2 - 4 * Real.sqrt 2 * m₁ * a * c + a ^ 2 * (1 - m₁ / D) := by
          have h1 : (b * s) ^ 2 = b ^ 2 * (m₁ / D) := by rw [mul_pow, hs_sq]
          have h2 : (2 * Real.sqrt 2 * m₁ - a * c) ^ 2 =
              8 * m₁ ^ 2 - 4 * Real.sqrt 2 * m₁ * a * c + a ^ 2 * (1 - m₁ / D) := by
            linear_combination 4 * m₁ ^ 2 * hsq2_sq + a ^ 2 * hc_sq
          exact le_trans (le_of_eq h1.symm) (le_trans hbs_sq (le_of_eq h2))
        -- Multiply `hstep1` by `D > 0`:
        have hstep2 : b ^ 2 * m₁ ≤
            8 * m₁ ^ 2 * D - 4 * Real.sqrt 2 * m₁ * a * (c * D) + a ^ 2 * (D - m₁) := by
          have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hD_pos)
          have hD_ne : D ≠ 0 := ne_of_gt hD_pos
          have hl : D * (b ^ 2 * (m₁ / D)) = b ^ 2 * m₁ := by
            rw [← mul_assoc, mul_comm D (b ^ 2), mul_assoc, mul_div_cancel₀ _ hD_ne]
          have hDm : D * (1 - m₁ / D) = D - m₁ := by
            rw [mul_sub, mul_one, mul_div_cancel₀ _ hD_ne]
          have hr : D * (8 * m₁ ^ 2 - 4 * Real.sqrt 2 * m₁ * a * c + a ^ 2 * (1 - m₁ / D)) =
              8 * m₁ ^ 2 * D - 4 * Real.sqrt 2 * m₁ * a * (c * D) + a ^ 2 * (D - m₁) := by
            linear_combination a ^ 2 * hDm
          exact le_trans (le_of_eq hl.symm) (le_trans hmul (le_of_eq hr))
        have hc_ge_quarter : 1 / 4 ≤ c := by
          have hc2_ge : (1 / 4 : ℝ) ^ 2 ≤ c ^ 2 := by
            rw [hc_sq]
            have : m₁ / D ≤ 15 / 16 := (div_le_iff₀ hD_pos).mpr (by linarith only [hcase])
            linarith only [this]
          exact (sq_le_sq₀ (by norm_num) hc_nonneg).mp hc2_ge
        have ha_le_4 : a ≤ 4 * Real.sqrt 2 * m₁ * c := by
          have hmul := mul_le_mul_of_nonneg_left hc_ge_quarter (show 0 ≤ 4 * Real.sqrt 2 * m₁ by positivity)
          linarith only [hv1_bound, hmul]
        have hneg_term : a * D * (a - 4 * Real.sqrt 2 * m₁ * c) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha_nonneg (le_of_lt hD_pos)) (by linarith only [ha_le_4])
        have hprod : (a ^ 2 + b ^ 2) * m₁ ≤ (8 * m₁ * D) * m₁ := by
          have hrew : (a ^ 2 + b ^ 2) * m₁ - (8 * m₁ * D) * m₁ =
              (b ^ 2 * m₁ - (8 * m₁ ^ 2 * D - 4 * Real.sqrt 2 * m₁ * a * (c * D) + a ^ 2 * (D - m₁))) +
              a * D * (a - 4 * Real.sqrt 2 * m₁ * c) := by ring
          linarith only [hstep2, hneg_term, hrew]
        exact (mul_le_mul_iff_left₀ hm1_pos).mp hprod
      have hm_quad : m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 + 10 * m₁ * (m₃ - m₁) ≤
          2 * m₁ ^ 2 + (1 - 2 * m₁) ^ 2 + 10 * m₁ * (1 - 3 * m₁) := by
        have hm3_eq : m₃ = 1 - m₁ - m₂ := by linarith only [hsum]
        have hdiff :
            (2 * m₁ ^ 2 + (1 - 2 * m₁) ^ 2 + 10 * m₁ * (1 - 3 * m₁)) -
            (m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 + 10 * m₁ * (m₃ - m₁)) =
            (m₂ - m₁) * (2 * (m₃ - m₁) + 10 * m₁) := by
          rw [hm3_eq]; ring
        have hnonneg : 0 ≤ (m₂ - m₁) * (2 * (m₃ - m₁) + 10 * m₁) :=
          mul_nonneg (by linarith only [hm12]) (by linarith only [hm12, hm23, hm1_pos])
        linarith only [hdiff, hnonneg]
      have hsquare :
          (1 / 5 + (2 / 5) * (2 * m₁ ^ 2 + (1 - 2 * m₁) ^ 2 + 10 * m₁ * (1 - 3 * m₁))) =
          3 / 4 - (48 / 5) * (m₁ - 1 / 8) ^ 2 := by ring
      have hsq_nn : 0 ≤ (m₁ - 1 / 8) ^ 2 := sq_nonneg _
      have hD_def : D = m₃ - m₁ := rfl
      linarith only [ha_sq, hb_sq, hkey, hD_def, hm_quad, hsquare, hsq_nn]
    · -- **Case 2 (`15 D < 16 m₁`)**:
      have hgt : 15 * D < 16 * m₁ := lt_of_not_ge hcase
      have hm3_nn : 0 ≤ m₃ := by linarith only [hm1_nonneg, hm12, hm23]
      have ha2 : a ^ 2 ≤ 2 * m₁ ^ 2 := by
        have h1 : a ^ 2 ≤ (Real.sqrt 2 * m₁) ^ 2 := (sq_le_sq₀ ha_nonneg (by positivity)).mpr hv1_bound
        linear_combination h1 + m₁ ^ 2 * hsq2_sq
      have hb2 : b ^ 2 ≤ 2 * m₃ ^ 2 := by
        have h1 : b ^ 2 ≤ (Real.sqrt 2 * m₃) ^ 2 := (sq_le_sq₀ hb_nonneg (by positivity)).mpr hb_bound
        linear_combination h1 + m₃ ^ 2 * hsq2_sq
      have hm2_eq : m₂ = 1 - m₁ - m₃ := by linarith only [hsum]
      have hm3_ge_third : 1 / 3 ≤ m₃ := by linarith only [hm12, hm23, hsum]
      have hm3_le : m₃ ≤ 31 / 61 := by
        have hD_def : D = m₃ - m₁ := rfl
        linarith only [hgt, hD_def, hm12, hsum]
      have hQ_le_a2 :
          (7 / 5 : ℝ) * m₁ ^ 2 + (2 / 5) * (1 - m₁ - m₃) ^ 2 + (7 / 5) * m₃ ^ 2 ≤
          (7 / 5 : ℝ) * ((1 - m₃) / 2) ^ 2 + (2 / 5) * (1 - (1 - m₃) / 2 - m₃) ^ 2 +
          (7 / 5) * m₃ ^ 2 := by
        have hfact :
            ((7 / 5 : ℝ) * ((1 - m₃) / 2) ^ 2 + (2 / 5) * (1 - (1 - m₃) / 2 - m₃) ^ 2 +
              (7 / 5) * m₃ ^ 2) -
            ((7 / 5 : ℝ) * m₁ ^ 2 + (2 / 5) * (1 - m₁ - m₃) ^ 2 + (7 / 5) * m₃ ^ 2) =
            ((1 - m₃) / 2 - m₁) * ((9 / 5) * m₁ + (1 / 10) * (1 - m₃)) := by ring
        have hpos : 0 ≤ ((1 - m₃) / 2 - m₁) * ((9 / 5) * m₁ + (1 / 10) * (1 - m₃)) :=
          mul_nonneg (by linarith only [hm12, hm2_eq]) (by linarith only [hm1_nonneg, hm3_le])
        linarith only [hfact, hpos]
      have hQa2_le :
          (7 / 5 : ℝ) * ((1 - m₃) / 2) ^ 2 + (2 / 5) * (1 - (1 - m₃) / 2 - m₃) ^ 2 +
          (7 / 5) * m₃ ^ 2 ≤ 11 / 20 := by
        have hle : (m₃ - 9 / 37) ^ 2 ≤ (31 / 61 - 9 / 37) ^ 2 :=
          (sq_le_sq₀ (by linarith only [hm3_ge_third]) (by norm_num)).mpr (by linarith only [hm3_le])
        have hq :
            (7 / 5 : ℝ) * ((1 - m₃) / 2) ^ 2 + (2 / 5) * (1 - (1 - m₃) / 2 - m₃) ^ 2 +
              (7 / 5) * m₃ ^ 2 =
            (37 / 20) * (m₃ - 9 / 37) ^ 2 + 63 / 185 := by ring
        linarith only [hle, hq]
      have hP_le :
          1 / 5 + (2 / 5) * (m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2) +
            (1 / 2) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) ≤
          1 / 5 + ((7 / 5) * m₁ ^ 2 + (2 / 5) * m₂ ^ 2 + (7 / 5) * m₃ ^ 2) := by
        linarith only [ha_sq, hb_sq, ha2, hb2]
      rw [hm2_eq] at hP_le ⊢
      linarith only [hP_le, hQ_le_a2, hQa2_le]

set_option maxHeartbeats 400000 in
/-- **Exact Uniqueness of the Maximizer in Eigencoordinates (Theorem 4 Uniqueness)**:
Equality `1/5 + (2/5)(m₁² + m₂² + m₃²) + (1/2)(v₁² + v₂² + v₃²) = 3/4` holds **if and only if**
`m₁ = m₂ = 1/8`, `m₃ = 3/4`, `v₁ = v₂ = 0`, and `v₃² = 5/8`. -/
theorem spin1_diag_equality_iff
    {m₁ m₂ m₃ v₁ v₂ v₃ : ℝ}
    (hm12 : m₁ ≤ m₂) (hm23 : m₂ ≤ m₃) (hsum : m₁ + m₂ + m₃ = 1)
    (hW : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      0 ≤ m₁ * n 0 ^ 2 + m₂ * n 1 ^ 2 + m₃ * n 2 ^ 2 +
          (1 / Real.sqrt 2) * (v₁ * n 0 + v₂ * n 1 + v₃ * n 2)) :
    (1 / 5 + (2 / 5) * (m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2) +
      (1 / 2) * (v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2) = 3 / 4) ↔
    (m₁ = 1 / 8 ∧ m₂ = 1 / 8 ∧ m₃ = 3 / 4 ∧ v₁ = 0 ∧ v₂ = 0 ∧ v₃ ^ 2 = 5 / 8) := by
  constructor
  · intro heq
    obtain ⟨hm1_nonneg, hv1_bound, hb_bound, hcs⟩ :=
      spin1_vec_bound_of_sphere_nonneg hm12 hm23 hW
    set a : ℝ := |v₁|
    set b : ℝ := Real.sqrt (v₂ ^ 2 + v₃ ^ 2)
    set D : ℝ := m₃ - m₁
    have hD_nonneg : 0 ≤ D := by dsimp [D]; linarith
    have ha_nonneg : 0 ≤ a := abs_nonneg _
    have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
    have ha_sq : a ^ 2 = v₁ ^ 2 := sq_abs _
    have hb_sq : b ^ 2 = v₂ ^ 2 + v₃ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    -- Eliminate `m₁ = 0` (which gives `P ≤ 3/5 < 3/4`)
    have hm1_pos : 0 < m₁ := by
      by_contra hle
      have hm1_zero : m₁ = 0 := by linarith
      have ha0 : a = 0 := by
        have : a ≤ 0 := by rw [hm1_zero, mul_zero] at hv1_bound; exact hv1_bound
        linarith
      have hb0 : b = 0 := by
        by_contra hbnz
        have hb_pos : 0 < b := lt_of_le_of_ne hb_nonneg (Ne.symm hbnz)
        let s : ℝ := min (1 / 2) (b / (2 * (Real.sqrt 2 * D + 1)))
        have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hb_pos (by positivity))
        have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
        let c : ℝ := Real.sqrt (1 - s ^ 2)
        have hcs_eq : c ^ 2 + s ^ 2 = 1 := by
          have hs2 : s ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := (sq_le_sq₀ (le_of_lt hs_pos) (by norm_num)).mpr hs_le_half
          rw [Real.sq_sqrt (by linarith)]; ring
        have hineq := hcs c s (Real.sqrt_nonneg _) (le_of_lt hs_pos) hcs_eq
        rw [hm1_zero, ha0, zero_mul, zero_add, zero_add] at hineq
        have hdiv : b ≤ Real.sqrt 2 * D * s := by
          have h1 : b * s ≤ (Real.sqrt 2 * D * s) * s := by linarith only [hineq]
          exact (mul_le_mul_iff_left₀ hs_pos).mp h1
        have hs_bound : s ≤ b / (2 * (Real.sqrt 2 * D + 1)) := min_le_right _ _
        have hden_pos : 0 < 2 * (Real.sqrt 2 * D + 1) := by positivity
        have h1 : Real.sqrt 2 * D * s ≤ Real.sqrt 2 * D * (b / (2 * (Real.sqrt 2 * D + 1))) :=
          mul_le_mul_of_nonneg_left hs_bound (by positivity)
        have h2 : Real.sqrt 2 * D * (b / (2 * (Real.sqrt 2 * D + 1))) < b := by
          rw [mul_div_assoc', div_lt_iff₀ hden_pos]
          have hlt : Real.sqrt 2 * D < 2 * (Real.sqrt 2 * D + 1) := by
            have : 0 ≤ Real.sqrt 2 * D := by positivity
            linarith
          calc
            Real.sqrt 2 * D * b < 2 * (Real.sqrt 2 * D + 1) * b :=
              mul_lt_mul_of_pos_right hlt hb_pos
            _ = b * (2 * (Real.sqrt 2 * D + 1)) := mul_comm _ _
        linarith only [hdiv, h1, h2]
      have hv1_z : v₁ = 0 := abs_eq_zero.mp ha0
      have hv23_z : v₂ ^ 2 + v₃ ^ 2 = 0 := by rw [← hb_sq, hb0]; norm_num
      have hm2_nn : 0 ≤ m₂ := by linarith
      have hm3_nn : 0 ≤ m₃ := by linarith
      have hsq_le : m₂ ^ 2 + m₃ ^ 2 ≤ 1 := by
        have hprod : 0 ≤ 2 * m₂ * m₃ := by positivity
        have hsum2 : (m₂ + m₃) ^ 2 = 1 := by rw [show m₂ + m₃ = 1 by linarith]; norm_num
        linarith only [hprod, hsum2]
      rw [hv1_z, hm1_zero] at heq
      linarith only [heq, hv23_z, hsq_le]
    -- Eliminate Case 2 (`15 D < 16 m₁`, which strictly gives `P < 3/4`)
    have hcase : 16 * m₁ ≤ 15 * D := by
      by_contra hgt
      have hgt' : 15 * D < 16 * m₁ := lt_of_not_ge hgt
      have hm3_nn : 0 ≤ m₃ := by linarith
      have ha2 : a ^ 2 ≤ 2 * m₁ ^ 2 := by
        have h1 : a ^ 2 ≤ (Real.sqrt 2 * m₁) ^ 2 := (sq_le_sq₀ ha_nonneg (by positivity)).mpr hv1_bound
        linear_combination h1 + m₁ ^ 2 * hsq2_sq
      have hb2 : b ^ 2 ≤ 2 * m₃ ^ 2 := by
        have h1 : b ^ 2 ≤ (Real.sqrt 2 * m₃) ^ 2 := (sq_le_sq₀ hb_nonneg (by positivity)).mpr hb_bound
        linear_combination h1 + m₃ ^ 2 * hsq2_sq
      have hm2_eq : m₂ = 1 - m₁ - m₃ := by linarith
      have hm3_ge_third : 1 / 3 ≤ m₃ := by linarith
      have hm3_le : m₃ ≤ 31 / 61 := by linarith
      have hQ_le_a2 :
          (7 / 5 : ℝ) * m₁ ^ 2 + (2 / 5) * (1 - m₁ - m₃) ^ 2 + (7 / 5) * m₃ ^ 2 ≤
          (7 / 5 : ℝ) * ((1 - m₃) / 2) ^ 2 + (2 / 5) * (1 - (1 - m₃) / 2 - m₃) ^ 2 +
          (7 / 5) * m₃ ^ 2 := by
        have hfact :
            ((7 / 5 : ℝ) * ((1 - m₃) / 2) ^ 2 + (2 / 5) * (1 - (1 - m₃) / 2 - m₃) ^ 2 +
              (7 / 5) * m₃ ^ 2) -
            ((7 / 5 : ℝ) * m₁ ^ 2 + (2 / 5) * (1 - m₁ - m₃) ^ 2 + (7 / 5) * m₃ ^ 2) =
            ((1 - m₃) / 2 - m₁) * ((9 / 5) * m₁ + (1 / 10) * (1 - m₃)) := by ring
        have hpos : 0 ≤ ((1 - m₃) / 2 - m₁) * ((9 / 5) * m₁ + (1 / 10) * (1 - m₃)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith only [hfact, hpos]
      have hQa2_lt :
          (7 / 5 : ℝ) * ((1 - m₃) / 2) ^ 2 + (2 / 5) * (1 - (1 - m₃) / 2 - m₃) ^ 2 +
          (7 / 5) * m₃ ^ 2 < 11 / 20 := by
        have hle : (m₃ - 9 / 37) ^ 2 ≤ (31 / 61 - 9 / 37) ^ 2 :=
          (sq_le_sq₀ (by linarith) (by norm_num)).mpr (by linarith)
        have hq :
            (7 / 5 : ℝ) * ((1 - m₃) / 2) ^ 2 + (2 / 5) * (1 - (1 - m₃) / 2 - m₃) ^ 2 +
              (7 / 5) * m₃ ^ 2 =
            (37 / 20) * (m₃ - 9 / 37) ^ 2 + 63 / 185 := by ring
        linarith only [hle, hq]
      have hlt : (7 / 5 : ℝ) * m₁ ^ 2 + (2 / 5) * m₂ ^ 2 + (7 / 5) * m₃ ^ 2 < 11 / 20 := by
        rw [hm2_eq]; linarith only [hQ_le_a2, hQa2_lt]
      linarith only [ha_sq, hb_sq, ha2, hb2, heq, hlt]
    -- Now we are in Case 1 (`16 m₁ ≤ 15 D`): trace exact equality through every step!
    have hD_pos : 0 < D := by linarith
    have hm1_lt_D : m₁ < D := by linarith
    let s : ℝ := Real.sqrt (m₁ / D)
    let c : ℝ := Real.sqrt (1 - m₁ / D)
    have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
    have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = m₁ / D := Real.sq_sqrt (div_nonneg (le_of_lt hm1_pos) (le_of_lt hD_pos))
    have hc_sq : c ^ 2 = 1 - m₁ / D := Real.sq_sqrt (by
      rw [sub_nonneg, div_le_one hD_pos]; exact le_of_lt hm1_lt_D)
    have hcs_eq : c ^ 2 + s ^ 2 = 1 := by linarith only [hs_sq, hc_sq]
    have hineq := hcs c s hc_nonneg hs_nonneg hcs_eq
    have hrhs_simp : m₁ + D * s ^ 2 = 2 * m₁ := by
      rw [hs_sq, mul_div_cancel₀ _ (ne_of_gt hD_pos)]; ring
    rw [hrhs_simp] at hineq
    have hc_le_one : c ≤ 1 := by
      have : c ^ 2 ≤ 1 ^ 2 := by
        have : 0 ≤ m₁ / D := div_nonneg (le_of_lt hm1_pos) (le_of_lt hD_pos)
        linarith only [hc_sq, this]
      exact (sq_le_sq₀ hc_nonneg (by norm_num)).mp this
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2m1_pos : 0 < Real.sqrt 2 * m₁ := mul_pos hsq2_pos hm1_pos
    have hrhs_nonneg : 0 ≤ 2 * Real.sqrt 2 * m₁ - a * c := by
      have h1 : a * c ≤ a * 1 := mul_le_mul_of_nonneg_left hc_le_one ha_nonneg
      linarith only [hv1_bound, h1, hsq2m1_pos]
    have hbs_sq : (b * s) ^ 2 ≤ (2 * Real.sqrt 2 * m₁ - a * c) ^ 2 :=
      (sq_le_sq₀ (mul_nonneg hb_nonneg hs_nonneg) hrhs_nonneg).mpr (by linarith only [hineq])
    have hstep1 : b ^ 2 * (m₁ / D) ≤
        8 * m₁ ^ 2 - 4 * Real.sqrt 2 * m₁ * a * c + a ^ 2 * (1 - m₁ / D) := by
      have h1 : (b * s) ^ 2 = b ^ 2 * (m₁ / D) := by rw [mul_pow, hs_sq]
      have h2 : (2 * Real.sqrt 2 * m₁ - a * c) ^ 2 =
          8 * m₁ ^ 2 - 4 * Real.sqrt 2 * m₁ * a * c + a ^ 2 * (1 - m₁ / D) := by
        linear_combination 4 * m₁ ^ 2 * hsq2_sq + a ^ 2 * hc_sq
      exact le_trans (le_of_eq h1.symm) (le_trans hbs_sq (le_of_eq h2))
    have hstep2 : b ^ 2 * m₁ ≤
        8 * m₁ ^ 2 * D - 4 * Real.sqrt 2 * m₁ * a * (c * D) + a ^ 2 * (D - m₁) := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hD_pos)
      have hD_ne : D ≠ 0 := ne_of_gt hD_pos
      have hl : D * (b ^ 2 * (m₁ / D)) = b ^ 2 * m₁ := by
        rw [← mul_assoc, mul_comm D (b ^ 2), mul_assoc, mul_div_cancel₀ _ hD_ne]
      have hDm : D * (1 - m₁ / D) = D - m₁ := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hD_ne]
      have hr : D * (8 * m₁ ^ 2 - 4 * Real.sqrt 2 * m₁ * a * c + a ^ 2 * (1 - m₁ / D)) =
          8 * m₁ ^ 2 * D - 4 * Real.sqrt 2 * m₁ * a * (c * D) + a ^ 2 * (D - m₁) := by
        linear_combination a ^ 2 * hDm
      exact le_trans (le_of_eq hl.symm) (le_trans hmul (le_of_eq hr))
    have hc_ge_quarter : 1 / 4 ≤ c := by
      have : (1 / 4 : ℝ) ^ 2 ≤ c ^ 2 := by
        rw [hc_sq]; have : m₁ / D ≤ 15 / 16 := (div_le_iff₀ hD_pos).mpr (by linarith only [hcase]); linarith only [this]
      exact (sq_le_sq₀ (by norm_num) hc_nonneg).mp this
    have hkey : a ^ 2 + b ^ 2 ≤ 8 * m₁ * D := by
      have ha_le_4 : a ≤ 4 * Real.sqrt 2 * m₁ * c := by
        have hmul := mul_le_mul_of_nonneg_left hc_ge_quarter (show 0 ≤ 4 * Real.sqrt 2 * m₁ by positivity)
        linarith only [hv1_bound, hmul]
      have hneg_term : a * D * (a - 4 * Real.sqrt 2 * m₁ * c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha_nonneg (le_of_lt hD_pos)) (by linarith only [ha_le_4])
      have hrew : (a ^ 2 + b ^ 2) * m₁ - (8 * m₁ * D) * m₁ =
          (b ^ 2 * m₁ - (8 * m₁ ^ 2 * D - 4 * Real.sqrt 2 * m₁ * a * (c * D) + a ^ 2 * (D - m₁))) +
          a * D * (a - 4 * Real.sqrt 2 * m₁ * c) := by ring
      have hprod : (a ^ 2 + b ^ 2) * m₁ ≤ (8 * m₁ * D) * m₁ := by linarith only [hstep2, hneg_term, hrew]
      exact (mul_le_mul_iff_left₀ hm1_pos).mp hprod
    have hm_quad : m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 + 10 * m₁ * (m₃ - m₁) ≤
        2 * m₁ ^ 2 + (1 - 2 * m₁) ^ 2 + 10 * m₁ * (1 - 3 * m₁) := by
      have hm3_eq : m₃ = 1 - m₁ - m₂ := by linarith only [hsum]
      have hdiff :
          (2 * m₁ ^ 2 + (1 - 2 * m₁) ^ 2 + 10 * m₁ * (1 - 3 * m₁)) -
          (m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 + 10 * m₁ * (m₃ - m₁)) =
          (m₂ - m₁) * (2 * (m₃ - m₁) + 10 * m₁) := by rw [hm3_eq]; ring
      have hnonneg : 0 ≤ (m₂ - m₁) * (2 * (m₃ - m₁) + 10 * m₁) :=
        mul_nonneg (by linarith only [hm12]) (by linarith only [hm12, hm23, hm1_pos])
      linarith only [hdiff, hnonneg]
    have hsquare :
        (1 / 5 + (2 / 5) * (2 * m₁ ^ 2 + (1 - 2 * m₁) ^ 2 + 10 * m₁ * (1 - 3 * m₁))) =
        3 / 4 - (48 / 5) * (m₁ - 1 / 8) ^ 2 := by ring
    have hD_def : D = m₃ - m₁ := rfl
    have hm1_eq : m₁ = 1 / 8 := by
      have hsq0 : (m₁ - 1 / 8) ^ 2 ≤ 0 := by linarith only [ha_sq, hb_sq, hkey, hD_def, hm_quad, hsquare, heq]
      have hzero : m₁ - 1 / 8 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      linarith only [hzero]
    have hm2_eq : m₂ = 1 / 8 := by
      have hquad_eq : m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 + 10 * m₁ * (m₃ - m₁) =
          2 * m₁ ^ 2 + (1 - 2 * m₁) ^ 2 + 10 * m₁ * (1 - 3 * m₁) := by
        have hsq0 : (m₁ - 1 / 8) ^ 2 = 0 := by rw [hm1_eq]; norm_num
        linarith only [ha_sq, hb_sq, hkey, hD_def, hm_quad, hsquare, heq, hsq0]
      have hm3_eq : m₃ = 1 - m₁ - m₂ := by linarith only [hsum]
      have hdiff : (m₂ - m₁) * (2 * (m₃ - m₁) + 10 * m₁) = 0 := by
        have : (2 * m₁ ^ 2 + (1 - 2 * m₁) ^ 2 + 10 * m₁ * (1 - 3 * m₁)) -
            (m₁ ^ 2 + m₂ ^ 2 + m₃ ^ 2 + 10 * m₁ * (m₃ - m₁)) =
            (m₂ - m₁) * (2 * (m₃ - m₁) + 10 * m₁) := by rw [hm3_eq]; ring
        linarith only [this, hquad_eq]
      have hpos2 : 0 < 2 * (m₃ - m₁) + 10 * m₁ := by linarith only [hm12, hm23, hm1_pos]
      have h0 : m₂ - m₁ = 0 := (mul_eq_zero.mp hdiff).resolve_right (ne_of_gt hpos2)
      linarith only [h0, hm1_eq]
    have hm3_eq : m₃ = 3 / 4 := by linarith only [hsum, hm1_eq, hm2_eq]
    have hab_eq : v₁ ^ 2 + v₂ ^ 2 + v₃ ^ 2 = 5 / 8 := by
      rw [hm1_eq, hm2_eq, hm3_eq] at heq; linarith only [heq]
    have hv1_zero : v₁ = 0 := by
      have hD_val : D = 5 / 8 := by linarith only [hD_def, hm1_eq, hm3_eq]
      have hc2_val : c ^ 2 = 4 / 5 := by rw [hc_sq, hm1_eq, hD_val]; norm_num
      have hc_gt : 1 / 2 < c := by
        have : (1 / 2 : ℝ) ^ 2 < c ^ 2 := by rw [hc2_val]; norm_num
        exact (sq_lt_sq₀ (by norm_num) hc_nonneg).mp this
      have hstrict : 0 ≤ D * (a * (a - 4 * Real.sqrt 2 * m₁ * c)) := by
        have heq_ab : (a ^ 2 + b ^ 2) * m₁ = 8 * m₁ ^ 2 * D := by
          rw [ha_sq, hb_sq, show v₁ ^ 2 + (v₂ ^ 2 + v₃ ^ 2) = 5 / 8 by linarith only [hab_eq], hm1_eq, hD_val]; norm_num
        have hrew : D * (a * (a - 4 * Real.sqrt 2 * m₁ * c)) =
            (8 * m₁ ^ 2 * D - 4 * Real.sqrt 2 * m₁ * a * (c * D) + a ^ 2 * (D - m₁)) - b ^ 2 * m₁ +
            ((a ^ 2 + b ^ 2) * m₁ - 8 * m₁ ^ 2 * D) := by ring
        linarith only [hstep2, heq_ab, hrew]
      have hstrict' : 0 ≤ a * (a - 4 * Real.sqrt 2 * m₁ * c) :=
        nonneg_of_mul_nonneg_right hstrict hD_pos
      have hneg_factor : a - 4 * Real.sqrt 2 * m₁ * c < 0 := by
        have hmul : 4 * Real.sqrt 2 * m₁ * (1 / 2) < 4 * Real.sqrt 2 * m₁ * c :=
          mul_lt_mul_of_pos_left hc_gt (by positivity)
        linarith only [hv1_bound, hmul, hsq2m1_pos]
      have ha_zero : a = 0 := by
        by_contra hanz
        have hapos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm hanz)
        have : a * (a - 4 * Real.sqrt 2 * m₁ * c) < 0 := mul_neg_of_pos_of_neg hapos hneg_factor
        linarith only [hstrict', this]
      exact abs_eq_zero.mp ha_zero
    have hv2_zero : v₂ = 0 := by
      have hW_swap : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
          0 ≤ m₂ * n 0 ^ 2 + m₁ * n 1 ^ 2 + m₃ * n 2 ^ 2 +
              (1 / Real.sqrt 2) * (v₂ * n 0 + v₁ * n 1 + v₃ * n 2) := by
        intro n hn
        have h := hW ![n 1, n 0, n 2] (by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linarith only [hn])
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
        linarith only [h]
      obtain ⟨_, hv2_b, _, hcs2⟩ :=
        spin1_vec_bound_of_sphere_nonneg (show m₂ ≤ m₁ by linarith only [hm1_eq, hm2_eq])
          (show m₁ ≤ m₃ by linarith only [hm1_eq, hm3_eq]) hW_swap
      set a2 : ℝ := |v₂|
      set b2 : ℝ := Real.sqrt (v₁ ^ 2 + v₃ ^ 2)
      have ha2_nn : 0 ≤ a2 := abs_nonneg _
      have hb2_nn : 0 ≤ b2 := Real.sqrt_nonneg _
      have ha2_sq : a2 ^ 2 = v₂ ^ 2 := sq_abs _
      have hb2_sq : b2 ^ 2 = v₁ ^ 2 + v₃ ^ 2 := Real.sq_sqrt (by positivity)
      have hD_val : D = 5 / 8 := by linarith only [hD_def, hm1_eq, hm3_eq]
      have hs2_sq : s ^ 2 = 1 / 5 := by rw [hs_sq, hm1_eq, hD_val]; norm_num
      have hc2_sq : c ^ 2 = 4 / 5 := by rw [hc_sq, hm1_eq, hD_val]; norm_num
      have hineq2 := hcs2 c s hc_nonneg hs_nonneg hcs_eq
      rw [hm2_eq, hm3_eq, hs2_sq] at hineq2
      have hc_gt : 1 / 2 < c := (sq_lt_sq₀ (by norm_num) hc_nonneg).mp (by rw [hc2_sq]; norm_num)
      have hrhs2 : 0 ≤ 2 * Real.sqrt 2 * (1 / 8) - a2 * c := by
        rw [hm2_eq] at hv2_b
        have : a2 * c ≤ a2 * 1 := mul_le_mul_of_nonneg_left hc_le_one ha2_nn
        linarith only [hv2_b, this, hsq2_pos]
      have hbs2 : (b2 * s) ^ 2 ≤ (2 * Real.sqrt 2 * (1 / 8) - a2 * c) ^ 2 :=
        (sq_le_sq₀ (mul_nonneg hb2_nn hs_nonneg) hrhs2).mpr (by linarith only [hineq2])
      have hsq_exp : b2 ^ 2 * (1 / 5) ≤ 1 / 8 - (1 / 2) * Real.sqrt 2 * a2 * c + a2 ^ 2 * (4 / 5) := by
        have h1 : (b2 * s) ^ 2 = b2 ^ 2 * (1 / 5) := by rw [mul_pow, hs2_sq]
        have h2 : (2 * Real.sqrt 2 * (1 / 8) - a2 * c) ^ 2 =
            1 / 8 - (1 / 2) * Real.sqrt 2 * a2 * c + a2 ^ 2 * (4 / 5) := by
          linear_combination (1 / 16 : ℝ) * hsq2_sq + a2 ^ 2 * hc2_sq
        exact le_trans (le_of_eq h1.symm) (le_trans hbs2 (le_of_eq h2))
      have hsum2 : a2 ^ 2 + b2 ^ 2 = 5 / 8 := by linarith only [ha2_sq, hb2_sq, hab_eq]
      have hstrict2 : 0 ≤ a2 * (a2 - (1 / 2) * Real.sqrt 2 * c) := by
        have hrew : a2 * (a2 - (1 / 2) * Real.sqrt 2 * c) =
            (1 / 8 - (1 / 2) * Real.sqrt 2 * a2 * c + a2 ^ 2 * (4 / 5) - b2 ^ 2 * (1 / 5)) +
            (1 / 5) * (a2 ^ 2 + b2 ^ 2 - 5 / 8) := by ring
        linarith only [hsq_exp, hsum2, hrew]
      have hneg2 : a2 - (1 / 2) * Real.sqrt 2 * c < 0 := by
        rw [hm2_eq] at hv2_b
        have hmul : (1 / 2 : ℝ) * Real.sqrt 2 * (1 / 2) < (1 / 2) * Real.sqrt 2 * c :=
          mul_lt_mul_of_pos_left hc_gt (by positivity)
        linarith only [hv2_b, hmul, hsq2_pos]
      have ha2_zero : a2 = 0 := by
        by_contra hanz
        have hapos : 0 < a2 := lt_of_le_of_ne ha2_nn (Ne.symm hanz)
        have : a2 * (a2 - (1 / 2) * Real.sqrt 2 * c) < 0 := mul_neg_of_pos_of_neg hapos hneg2
        linarith only [hstrict2, this]
      exact abs_eq_zero.mp ha2_zero
    have hv3_sq : v₃ ^ 2 = 5 / 8 := by
      rw [hv1_zero, hv2_zero] at hab_eq; linarith only [hab_eq]
    exact ⟨hm1_eq, hm2_eq, hm3_eq, hv1_zero, hv2_zero, hv3_sq⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, hv3⟩
    linarith only [hv3]

/-! ### Full Matrix-Level Theorem 4 for Arbitrary Trace-One Hermitian Operators on `ℂ³` -/

/-- Spin-1 angular momentum generators `J_x, J_y, J_z` in the Cartesian basis `{|x⟩, |y⟩, |z⟩}`. -/
def spin1Jx : Matrix (Fin 3) (Fin 3) ℂ := ![![0, 0, 0], ![0, 0, -I], ![0, I, 0]]
def spin1Jy : Matrix (Fin 3) (Fin 3) ℂ := ![![0, 0, I], ![0, 0, 0], ![-I, 0, 0]]
def spin1Jz : Matrix (Fin 3) (Fin 3) ℂ := ![![0, -I, 0], ![I, 0, 0], ![0, 0, 0]]

/-- Real symmetric part `R = Re(ρ)` of a `3 × 3` complex matrix `ρ`. -/
def realPart3 (ρ : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (ρ i j).re

/-- Dipole expectation vector `v = (Re Tr(ρ J_x), Re Tr(ρ J_y), Re Tr(ρ J_z))`. -/
def dipoleVec (ρ : Matrix (Fin 3) (Fin 3) ℂ) : Fin 3 → ℝ :=
  ![(Matrix.trace (ρ * spin1Jx)).re,
    (Matrix.trace (ρ * spin1Jy)).re,
    (Matrix.trace (ρ * spin1Jz)).re]

/-- Canonical `SU(2)` Stratonovich–Weyl spin-1 Wigner kernel `Δ₁(n)` on `S²`. -/
def spin1Kernel (n : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (spin1A : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
  (spin1B : ℂ) • ((n 0 : ℂ) • spin1Jx + (n 1 : ℂ) • spin1Jy + (n 2 : ℂ) • spin1Jz) -
  (spin1C : ℂ) • Matrix.of (fun i j : Fin 3 => ((n i * n j : ℝ) : ℂ))

/-- Canonical spin-1 Wigner function `W_ρ(n) = Re Tr(ρ Δ₁(n))`. -/
def spin1Wigner (ρ : Matrix (Fin 3) (Fin 3) ℂ) (n : Fin 3 → ℝ) : ℝ :=
  (Matrix.trace (ρ * spin1Kernel n)).re

/-- Purity `P(ρ) = Re Tr(ρ²)` of a `3 × 3` Hermitian operator `ρ`. -/
def spin1Purity (ρ : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (Matrix.trace (ρ * ρ)).re

lemma realPart3_isHermitian {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hH : ρ.IsHermitian) :
    (realPart3 ρ).IsHermitian := by
  ext i j
  have hij := congrArg Complex.re (congrFun (congrFun hH i) j)
  simpa [realPart3, Matrix.conjTranspose_apply] using hij

/-- Exact Cartesian Wigner identity: `W_ρ(n) = A + B (n · v) - C (nᵀ R n)` for every
trace-one Hermitian `3 × 3` matrix `ρ`. -/
theorem spin1_matrix_wigner_eq {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : ρ.IsHermitian) (htr : Matrix.trace ρ = 1) (n : Fin 3 → ℝ) :
    spin1Wigner ρ n =
      spin1A + spin1B * (n 0 * dipoleVec ρ 0 + n 1 * dipoleVec ρ 1 + n 2 * dipoleVec ρ 2) -
      spin1C * (∑ i : Fin 3, ∑ j : Fin 3, n i * realPart3 ρ i j * n j) := by
  have hsym : ∀ i j : Fin 3, (ρ j i).re = (ρ i j).re := fun i j => by
    have h := congrArg Complex.re (congrFun (congrFun hH i) j)
    simpa [Matrix.conjTranspose_apply] using h
  unfold spin1Wigner spin1Kernel
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, htr,
    Complex.sub_re, Complex.add_re, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, mul_one, dipoleVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  congr 1
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, realPart3]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym j i]; ring

/-- Exact Cartesian purity identity: `Tr(ρ²) = Tr(R²) + (1/2) ‖v‖²` for every
Hermitian `3 × 3` matrix `ρ`. -/
theorem spin1_matrix_purity_eq {ρ : Matrix (Fin 3) (Fin 3) ℂ} (hH : ρ.IsHermitian) :
    spin1Purity ρ =
      (∑ i : Fin 3, ∑ j : Fin 3, (realPart3 ρ i j) ^ 2) +
      (1 / 2) * (dipoleVec ρ 0 ^ 2 + dipoleVec ρ 1 ^ 2 + dipoleVec ρ 2 ^ 2) := by
  have him00 : (ρ 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have him11 : (ρ 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have him22 : (ρ 2 2).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 2) 2)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have hsym01 : (ρ 1 0).re = (ρ 0 1).re := by
    have h := congrArg Complex.re (congrFun (congrFun hH 0) 1)
    simpa [Matrix.conjTranspose_apply] using h
  have hsym02 : (ρ 2 0).re = (ρ 0 2).re := by
    have h := congrArg Complex.re (congrFun (congrFun hH 0) 2)
    simpa [Matrix.conjTranspose_apply] using h
  have hsym12 : (ρ 2 1).re = (ρ 1 2).re := by
    have h := congrArg Complex.re (congrFun (congrFun hH 1) 2)
    simpa [Matrix.conjTranspose_apply] using h
  have him01 : (ρ 1 0).im = -(ρ 0 1).im := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have him02 : (ρ 2 0).im = -(ρ 0 2).im := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 2)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have him12 : (ρ 2 1).im = -(ρ 1 2).im := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 2)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  -- Expand matrix trace & multiplication BEFORE unfolding `spin1Jx, spin1Jy, spin1Jz`!
  unfold spin1Purity dipoleVec realPart3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [spin1Jx, spin1Jy, spin1Jz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.zero_re, Complex.zero_im]
  rw [him00, him11, him22, hsym01, hsym02, hsym12, him01, him02, him12]
  ring

/-- **Theorem 4 (Exact Spin-1 Wigner-Bounded Purity Bound, Full Matrix Level)**:
For *every* trace-one Hermitian operator `ρ` on `ℂ³` and *every* lower bound `W_min ≤ 1/3`,
if `W_ρ(n) ≥ W_min` for all `n ∈ S²`, then
`Tr(ρ²) - 1/3 ≤ (5/12) (1 - 3 W_min)²`. -/
theorem spin1_wigner_bounded_purity_bound {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : ρ.IsHermitian) (htr : Matrix.trace ρ = 1)
    {Wmin : ℝ} (hWle : Wmin ≤ 1 / 3)
    (hW : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → Wmin ≤ spin1Wigner ρ n) :
    spin1Purity ρ - 1 / 3 ≤ (5 / 12) * (1 - 3 * Wmin) ^ 2 := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := realPart3 ρ
  have hRH : R.IsHermitian := realPart3_isHermitian hH
  have hRtr : Matrix.trace R = 1 := by
    have h := congrArg Complex.re htr
    simpa [R, realPart3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using h
  -- Orthogonally diagonalize `R` using Mathlib's real spectral theorem!
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hRH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let ev : Fin 3 → ℝ := hRH.eigenvalues
  have hspec : R = U * Matrix.diagonal ev * Uᵀ := by
    have h := hRH.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUTU : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hRH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUT : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hRH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  -- Rotate the dipole vector `v` into the eigenbasis of `R`: `w = Uᵀ v`!
  let v : Fin 3 → ℝ := dipoleVec ρ
  let w : Fin 3 → ℝ := Uᵀ.mulVec v
  -- Traces and norms are invariant under orthogonal `U`!
  have hev_sum : ev 0 + ev 1 + ev 2 = 1 := by
    have htr_eq : Matrix.trace R = Matrix.trace (Matrix.diagonal ev) := by
      rw [hspec, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul]
    rw [hRtr] at htr_eq
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr_eq.symm
  have hR2_eq : (∑ i : Fin 3, ∑ j : Fin 3, (R i j) ^ 2) = ev 0 ^ 2 + ev 1 ^ 2 + ev 2 ^ 2 := by
    have hRR : Matrix.trace (R * R) = ∑ i : Fin 3, ∑ j : Fin 3, (R i j) ^ 2 := by
      have hsym : ∀ i j, R j i = R i j := fun i j => by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hRH i) j
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]; ring
    have hdiag : Matrix.trace (R * R) = Matrix.trace (Matrix.diagonal ev * Matrix.diagonal ev) := by
      calc
        Matrix.trace (R * R)
            = Matrix.trace ((U * Matrix.diagonal ev * Uᵀ) * (U * Matrix.diagonal ev * Uᵀ)) := by
              rw [hspec]
        _ = Matrix.trace (U * (Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal ev) * Uᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Matrix.diagonal ev * Matrix.diagonal ev) := by
              rw [hUTU, Matrix.mul_one, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul]
    rw [← hRR, hdiag]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul_diagonal, Fin.sum_univ_three, sq]
  have hw_norm : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    have hdot : dotProduct w w = dotProduct v v := by
      dsimp [w]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUUT,
          Matrix.one_mulVec]
    simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
  -- Transferred sphere positivity in eigenbasis: for any unit `y ∈ S²`, test `n = U y`!
  have hW_eig : ∀ y : Fin 3 → ℝ, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 →
      0 ≤ (spin1A - Wmin - spin1C * ev 0) * y 0 ^ 2 +
          (spin1A - Wmin - spin1C * ev 1) * y 1 ^ 2 +
          (spin1A - Wmin - spin1C * ev 2) * y 2 ^ 2 +
          spin1B * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2) := by
    intro y hy
    let n : Fin 3 → ℝ := U.mulVec y
    have hn_unit : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      have hdot : dotProduct n n = dotProduct y y := by
        dsimp [n]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUTU,
            Matrix.one_mulVec]
      simpa [dotProduct, Fin.sum_univ_three, sq] using hdot.trans (by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hy)
    have hWn := hW n hn_unit
    rw [spin1_matrix_wigner_eq hH htr n] at hWn
    have hnv : n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = w 0 * y 0 + w 1 * y 1 + w 2 * y 2 := by
      have h1 : dotProduct n v = dotProduct w y := by
        dsimp [n, w]
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simpa [dotProduct, Fin.sum_univ_three] using h1
    have hnRn : (∑ i : Fin 3, ∑ j : Fin 3, n i * R i j * n j) =
        ev 0 * y 0 ^ 2 + ev 1 * y 1 ^ 2 + ev 2 * y 2 ^ 2 := by
      have h1 : (∑ i : Fin 3, ∑ j : Fin 3, n i * R i j * n j) = dotProduct n (R.mulVec n) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      have hRU : R * U = U * Matrix.diagonal ev := by
        rw [hspec, Matrix.mul_assoc, hUTU, Matrix.mul_one]
      have h2 : dotProduct n (R.mulVec n) = dotProduct y ((Matrix.diagonal ev).mulVec y) := by
        dsimp [n]
        rw [Matrix.mulVec_mulVec, hRU, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec]
      rw [h1, h2]
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
    rw [hnv, hnRn] at hWn
    have hrew :
        (spin1A - Wmin - spin1C * ev 0) * y 0 ^ 2 +
        (spin1A - Wmin - spin1C * ev 1) * y 1 ^ 2 +
        (spin1A - Wmin - spin1C * ev 2) * y 2 ^ 2 +
        spin1B * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2) =
        (spin1A - Wmin) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) +
        spin1B * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2) -
        spin1C * (ev 0 * y 0 ^ 2 + ev 1 * y 1 ^ 2 + ev 2 * y 2 ^ 2) := by ring
    rw [hrew, hy]
    linarith
  -- Define `M`-eigenvalues `μ_k = A - W_min - C * ev_k` summing to `κ = 1 - 3 W_min ≥ 0`!
  set κ : ℝ := 1 - 3 * Wmin
  have hκ_nonneg : 0 ≤ κ := by linarith
  let μ : Fin 3 → ℝ := fun k => spin1A - Wmin - spin1C * ev k
  have hμ_sum : μ 0 + μ 1 + μ 2 = κ := by
    dsimp [μ, κ]
    linear_combination -spin1C * hev_sum + spin1_trace_const
  -- Purity identity in terms of `μ` and `w`!
  have hpurity_μ : spin1Purity ρ - 1 / 3 =
      (2 / 5) * (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 - κ ^ 2 / 3) +
      (1 / 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    rw [spin1_matrix_purity_eq hH, hR2_eq, ← hw_norm]
    have hC2 := spin1C_sq
    have htrC := spin1_trace_const
    have hev0 : spin1C * ev 0 = spin1A - Wmin - μ 0 := by dsimp [μ]; ring
    have hev1 : spin1C * ev 1 = spin1A - Wmin - μ 1 := by dsimp [μ]; ring
    have hev2 : spin1C * ev 2 = spin1A - Wmin - μ 2 := by dsimp [μ]; ring
    have hsq_id : (5 / 2 : ℝ) * (ev 0 ^ 2 + ev 1 ^ 2 + ev 2 ^ 2 - 1 / 3) =
        (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 - κ ^ 2 / 3) := by
      have h1 : (5 / 2 : ℝ) * (ev 0 ^ 2 + ev 1 ^ 2 + ev 2 ^ 2) =
          (spin1C * ev 0) ^ 2 + (spin1C * ev 1) ^ 2 + (spin1C * ev 2) ^ 2 := by
        linear_combination -(ev 0 ^ 2 + ev 1 ^ 2 + ev 2 ^ 2) * hC2
      rw [hev0, hev1, hev2] at h1
      have hlin : 3 * spin1A - 3 * Wmin - κ = spin1C := by dsimp [κ]; linarith
      have h2 :
          (spin1A - Wmin - μ 0) ^ 2 + (spin1A - Wmin - μ 1) ^ 2 + (spin1A - Wmin - μ 2) ^ 2 -
            5 / 6 - (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 - κ ^ 2 / 3) =
          -2 * (spin1A - Wmin) * (μ 0 + μ 1 + μ 2 - κ) +
          (1 / 3) * ((3 * spin1A - 3 * Wmin - κ) ^ 2 - 5 / 2) := by ring
      rw [hμ_sum, sub_self, mul_zero, zero_add, hlin, hC2, sub_self, mul_zero] at h2
      linarith
    linarith
  -- Case split on `κ = 0` vs `κ > 0`!
  by_cases hκ0 : κ = 0
  · have hμ0_nn : 0 ≤ μ 0 := by
      have h1 := hW_eig ![1, 0, 0] (by norm_num)
      have h2 := hW_eig ![-1, 0, 0] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      dsimp [μ]; linarith
    have hμ1_nn : 0 ≤ μ 1 := by
      have h1 := hW_eig ![0, 1, 0] (by norm_num)
      have h2 := hW_eig ![0, -1, 0] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      dsimp [μ]; linarith
    have hμ2_nn : 0 ≤ μ 2 := by
      have h1 := hW_eig ![0, 0, 1] (by norm_num)
      have h2 := hW_eig ![0, 0, -1] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      dsimp [μ]; linarith
    have hμ0 : μ 0 = 0 := by linarith
    have hμ1 : μ 1 = 0 := by linarith
    have hμ2 : μ 2 = 0 := by linarith
    have hw0 : w 0 = 0 := by
      have h1 := hW_eig ![1, 0, 0] (by norm_num)
      have h2 := hW_eig ![-1, 0, 0] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      have hB := spin1B_pos
      have hmul0 : spin1B * w 0 = 0 := by dsimp [μ] at hμ0; linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt hB)
    have hw1 : w 1 = 0 := by
      have h1 := hW_eig ![0, 1, 0] (by norm_num)
      have h2 := hW_eig ![0, -1, 0] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      have hB := spin1B_pos
      have hmul1 : spin1B * w 1 = 0 := by dsimp [μ] at hμ1; linarith
      exact (mul_eq_zero.mp hmul1).resolve_left (ne_of_gt hB)
    have hw2 : w 2 = 0 := by
      have h1 := hW_eig ![0, 0, 1] (by norm_num)
      have h2 := hW_eig ![0, 0, -1] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      have hB := spin1B_pos
      have hmul2 : spin1B * w 2 = 0 := by dsimp [μ] at hμ2; linarith
      exact (mul_eq_zero.mp hmul2).resolve_left (ne_of_gt hB)
    rw [hpurity_μ, hκ0, hμ0, hμ1, hμ2, hw0, hw1, hw2]; norm_num
  · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ_nonneg (Ne.symm hκ0)
    have hsort : ∀ (x₀ x₁ x₂ u₀ u₁ u₂ : ℝ),
        x₀ + x₁ + x₂ = 1 →
        (∀ y : Fin 3 → ℝ, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 →
          0 ≤ x₀ * y 0 ^ 2 + x₁ * y 1 ^ 2 + x₂ * y 2 ^ 2 +
              (1 / Real.sqrt 2) * (u₀ * y 0 + u₁ * y 1 + u₂ * y 2)) →
        1 / 5 + (2 / 5) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) +
          (1 / 2) * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) ≤ 3 / 4 := by
      intro x₀ x₁ x₂ u₀ u₁ u₂ hxsum hxW
      have hperm : ∀ (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ),
          a₀ ≤ a₁ → a₁ ≤ a₂ →
          a₀ + a₁ + a₂ = 1 →
          a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2 →
          b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 = u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2 →
          (∀ y : Fin 3 → ℝ, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 →
            0 ≤ a₀ * y 0 ^ 2 + a₁ * y 1 ^ 2 + a₂ * y 2 ^ 2 +
                (1 / Real.sqrt 2) * (b₀ * y 0 + b₁ * y 1 + b₂ * y 2)) →
          1 / 5 + (2 / 5) * (x₀ ^ 2 + x₁ ^ 2 + x₂ ^ 2) +
            (1 / 2) * (u₀ ^ 2 + u₁ ^ 2 + u₂ ^ 2) ≤ 3 / 4 := by
        intro a₀ a₁ a₂ b₀ b₁ b₂ h01 h12 hs hsq1 hsq2 hWa
        rw [← hsq1, ← hsq2]
        exact spin1_diag_purity_bound h01 h12 hs hWa
      rcases le_total x₀ x₁ with h01 | h10
      · rcases le_total x₁ x₂ with h12 | h21
        · exact spin1_diag_purity_bound h01 h12 hxsum hxW
        · rcases le_total x₀ x₂ with h02 | h20
          · exact hperm x₀ x₂ x₁ u₀ u₂ u₁ h02 h21 (by linarith) (by ring) (by ring) fun y hy => by
              have h := hxW ![y 0, y 2, y 1] (by simp; linarith)
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
          · exact hperm x₂ x₀ x₁ u₂ u₀ u₁ h20 h01 (by linarith) (by ring) (by ring) fun y hy => by
              have h := hxW ![y 1, y 2, y 0] (by simp; linarith)
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
      · rcases le_total x₀ x₂ with h02 | h20
        · exact hperm x₁ x₀ x₂ u₁ u₀ u₂ h10 h02 (by linarith) (by ring) (by ring) fun y hy => by
            have h := hxW ![y 1, y 0, y 2] (by simp; linarith)
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
        · rcases le_total x₁ x₂ with h12 | h21
          · exact hperm x₁ x₂ x₀ u₁ u₂ u₀ h12 h20 (by linarith) (by ring) (by ring) fun y hy => by
              have h := hxW ![y 2, y 0, y 1] (by simp; linarith)
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
          · exact hperm x₂ x₁ x₀ u₂ u₁ u₀ h21 h10 (by linarith) (by ring) (by ring) fun y hy => by
              have h := hxW ![y 2, y 1, y 0] (by simp; linarith)
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
    have hscaled := hsort (μ 0 / κ) (μ 1 / κ) (μ 2 / κ) (w 0 / κ) (w 1 / κ) (w 2 / κ)
      (by field_simp [ne_of_gt hκ_pos]; exact hμ_sum)
      (fun y hy => by
        have h := hW_eig y hy
        have hdiv : 0 ≤ ((μ 0 * y 0 ^ 2 + μ 1 * y 1 ^ 2 + μ 2 * y 2 ^ 2 +
            (1 / Real.sqrt 2) * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2)) / κ) :=
          div_nonneg (by simpa [μ, spin1B] using h) (le_of_lt hκ_pos)
        have hrew : (μ 0 * y 0 ^ 2 + μ 1 * y 1 ^ 2 + μ 2 * y 2 ^ 2 +
            (1 / Real.sqrt 2) * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2)) / κ =
            (μ 0 / κ) * y 0 ^ 2 + (μ 1 / κ) * y 1 ^ 2 + (μ 2 / κ) * y 2 ^ 2 +
            (1 / Real.sqrt 2) * ((w 0 / κ) * y 0 + (w 1 / κ) * y 1 + (w 2 / κ) * y 2) := by
          field_simp [ne_of_gt hκ_pos]
        linarith)
    rw [hpurity_μ]
    have hsub :
        1 / 5 + (2 / 5) * ((μ 0 / κ) ^ 2 + (μ 1 / κ) ^ 2 + (μ 2 / κ) ^ 2) +
          (1 / 2) * ((w 0 / κ) ^ 2 + (w 1 / κ) ^ 2 + (w 2 / κ) ^ 2) - 1 / 3 ≤ 5 / 12 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg κ)
    have hident :
        κ ^ 2 * (1 / 5 + (2 / 5) * ((μ 0 / κ) ^ 2 + (μ 1 / κ) ^ 2 + (μ 2 / κ) ^ 2) +
          (1 / 2) * ((w 0 / κ) ^ 2 + (w 1 / κ) ^ 2 + (w 2 / κ) ^ 2) - 1 / 3) =
        (2 / 5) * (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 - κ ^ 2 / 3) +
        (1 / 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
      field_simp [ne_of_gt hκ_pos]; ring
    rw [hident] at hmul
    linarith

/-- **Corollary 4A (Exact Ordinary Wigner-Positive Purity Threshold for Spin-1)**:
Every trace-one Hermitian operator `ρ` on `ℂ³` with everywhere non-negative spin-1 Wigner
function satisfies `Tr(ρ²) ≤ 3/4`. Equivalently, every spin-1 state with purity `> 3/4`
is necessarily Wigner-negative! -/
theorem spin1_wigner_positive_purity_le_three_quarters {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : ρ.IsHermitian) (htr : Matrix.trace ρ = 1)
    (hWP : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → 0 ≤ spin1Wigner ρ n) :
    spin1Purity ρ ≤ 3 / 4 := by
  have h := spin1_wigner_bounded_purity_bound hH htr (Wmin := 0) (by norm_num) hWP
  linarith

/-- **Corollary 4B (Pure-State Shallowest Negative Well Theorem for Spin-1)**:
Every spin-1 state with purity `Tr(ρ²) = 1` (in particular, every pure spin-1 state)
cannot have its Wigner function strictly bounded below by `1/3 - 2√10/15 ≈ -0.088304` —
that is, its Wigner minimum is `≤ 1/3 - 2√10/15 < 0`! -/
theorem spin1_pure_state_shallowest_well {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : ρ.IsHermitian) (htr : Matrix.trace ρ = 1) (hpure : spin1Purity ρ = 1)
    {Wmin : ℝ} (hW : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → Wmin ≤ spin1Wigner ρ n) :
    Wmin ≤ 1 / 3 - 2 * Real.sqrt 10 / 15 := by
  have hWle : Wmin ≤ 1 / 3 := by
    have hx := hW ![1, 0, 0] (by norm_num)
    have hx' := hW ![-1, 0, 0] (by norm_num)
    have hy := hW ![0, 1, 0] (by norm_num)
    have hy' := hW ![0, -1, 0] (by norm_num)
    have hz := hW ![0, 0, 1] (by norm_num)
    have hz' := hW ![0, 0, -1] (by norm_num)
    rw [spin1_matrix_wigner_eq hH htr] at hx hx' hy hy' hz hz'
    have htr_re : (ρ 0 0).re + (ρ 1 1).re + (ρ 2 2).re = 1 := by
      have h := congrArg Complex.re htr
      simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using h
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      realPart3] at hx hx' hy hy' hz hz'
    have hsum6 : 6 * Wmin ≤ 6 * spin1A - 2 * spin1C * ((ρ 0 0).re + (ρ 1 1).re + (ρ 2 2).re) := by
      linarith
    rw [htr_re, mul_one] at hsum6
    have hC := spin1_trace_const
    linarith
  have hbound := spin1_wigner_bounded_purity_bound hH htr hWle hW
  rw [hpure] at hbound
  have hsq : (2 * Real.sqrt 10 / 5) ^ 2 ≤ (1 - 3 * Wmin) ^ 2 := by
    have h10 : Real.sqrt 10 ^ 2 = 10 := sqrt10_sq
    nlinarith
  have h1 : 0 ≤ 1 - 3 * Wmin := by linarith
  have h2 : 0 ≤ 2 * Real.sqrt 10 / 5 := by positivity
  have hle : 2 * Real.sqrt 10 / 5 ≤ 1 - 3 * Wmin := (sq_le_sq₀ h2 h1).mp hsq
  linarith

/-- Explicit depolarized spin-1 coherent state `ρ_λ = λ |1,1⟩⟨1,1| + (1 - λ) I/3`
in the Cartesian basis (`|1,1⟩ = (1, i, 0)/√2`). -/
def spin1DepolCoherent (lam : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![((1 / 3 + lam / 6 : ℝ) : ℂ), -((lam / 2 : ℝ) : ℂ) * I, 0],
    ![((lam / 2 : ℝ) : ℂ) * I, ((1 / 3 + lam / 6 : ℝ) : ℂ), 0],
    ![0, 0, ((1 / 3 - lam / 3 : ℝ) : ℂ)]]

/-- **Sharpness of Theorem 4**: for *every* `λ ≥ 0` (including `λ > 1` on the unrestricted
trace-one Hermitian hyperplane, and physical density matrices for `λ ∈ [0, 1]`), the
depolarized spin-1 coherent operator `ρ_λ = λ |1,1⟩⟨1,1| + (1 - λ) I/3` is Hermitian,
trace-one, has purity `1/3 + (2/3) λ²`, and satisfies exact equality
`W_{ρ_λ}(n) ≥ 1/3 - (2√10/15) λ` for all `n ∈ S²` (with exact attainment at
`n = (√(4/5), 0, -1/√5)`). In particular, `λ = √10 / 4` gives an everywhere
Wigner-positive physical state with exact purity `3/4`! -/
theorem spin1_depolarized_coherent_attains_bound (lam : ℝ) (h0 : 0 ≤ lam) :
    (spin1DepolCoherent lam).IsHermitian ∧
    Matrix.trace (spin1DepolCoherent lam) = 1 ∧
    spin1Purity (spin1DepolCoherent lam) = 1 / 3 + (2 / 3) * lam ^ 2 ∧
    (∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      1 / 3 - (2 * Real.sqrt 10 / 15) * lam ≤ spin1Wigner (spin1DepolCoherent lam) n) ∧
    spin1Wigner (spin1DepolCoherent lam) ![Real.sqrt (4 / 5), 0, -(1 / Real.sqrt 5)] =
      1 / 3 - (2 * Real.sqrt 10 / 15) * lam := by
  have hH : (spin1DepolCoherent lam).IsHermitian := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;>
      simp [spin1DepolCoherent]
  have htr : Matrix.trace (spin1DepolCoherent lam) = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    simp only [spin1DepolCoherent, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_cast; ring
  have hdip0 : dipoleVec (spin1DepolCoherent lam) 0 = 0 := by
    unfold dipoleVec
    simp only [Matrix.cons_val_zero, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    simp [spin1DepolCoherent, spin1Jx]
  have hdip1 : dipoleVec (spin1DepolCoherent lam) 1 = 0 := by
    unfold dipoleVec
    simp only [Matrix.cons_val_one, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    simp [spin1DepolCoherent, spin1Jy]
  have hdip2 : dipoleVec (spin1DepolCoherent lam) 2 = lam := by
    unfold dipoleVec
    simp only [Matrix.cons_val, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    simp [spin1DepolCoherent, spin1Jz]
  have hpur : spin1Purity (spin1DepolCoherent lam) = 1 / 3 + (2 / 3) * lam ^ 2 := by
    rw [spin1_matrix_purity_eq hH, hdip0, hdip1, hdip2]
    simp only [realPart3, Fin.sum_univ_three, spin1DepolCoherent,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re]
    ring
  have hW_formula : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      spin1Wigner (spin1DepolCoherent lam) n =
      1 / 3 - (2 * Real.sqrt 10 / 15) * lam +
      (Real.sqrt 10 / 4) * lam * (n 2 + 1 / Real.sqrt 5) ^ 2 := by
    intro n hn
    rw [spin1_matrix_wigner_eq hH htr n, hdip0, hdip1, hdip2]
    have hquad :
        (∑ i : Fin 3, ∑ j : Fin 3, n i * realPart3 (spin1DepolCoherent lam) i j * n j) =
          (1 / 3 + lam / 6) * (n 0 ^ 2 + n 1 ^ 2) + (1 / 3 - lam / 3) * n 2 ^ 2 := by
      simp [spin1DepolCoherent, realPart3, Fin.sum_univ_three]; ring
    rw [hquad]
    have hn01 : n 0 ^ 2 + n 1 ^ 2 = 1 - n 2 ^ 2 := by linarith
    rw [hn01]
    unfold spin1A spin1B spin1C
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [hsq10]
    field_simp [ne_of_gt hsq5_pos, ne_of_gt hsq2_pos]
    ring_nf
    rw [hsq2, hsq5]
    ring
  refine ⟨hH, htr, hpur, ?_, ?_⟩
  · intro n hn
    rw [hW_formula n hn]
    have : 0 ≤ (Real.sqrt 10 / 4) * lam * (n 2 + 1 / Real.sqrt 5) ^ 2 := by positivity
    linarith
  · have hunit : Real.sqrt (4 / 5) ^ 2 + (0 : ℝ) ^ 2 + (-(1 / Real.sqrt 5)) ^ 2 = 1 := by
      rw [Real.sq_sqrt (by norm_num)]
      have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [ne_of_gt h5pos]
      linarith
    have h := hW_formula ![Real.sqrt (4 / 5), 0, -(1 / Real.sqrt 5)] hunit
    simp only [Matrix.cons_val] at h
    rw [h]
    ring

/-- Explicit attainment of exact purity `3/4` by the critical depolarized spin-1 coherent state
(`λ = √10 / 4`). -/
theorem spin1_critical_coherent_attains_three_quarters :
    (spin1DepolCoherent (Real.sqrt 10 / 4)).IsHermitian ∧
    Matrix.trace (spin1DepolCoherent (Real.sqrt 10 / 4)) = 1 ∧
    spin1Purity (spin1DepolCoherent (Real.sqrt 10 / 4)) = 3 / 4 ∧
    (∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
      0 ≤ spin1Wigner (spin1DepolCoherent (Real.sqrt 10 / 4)) n) := by
  have h10 : Real.sqrt 10 ^ 2 = 10 := sqrt10_sq
  have ⟨hH, htr, hpur, hW, _⟩ :=
    spin1_depolarized_coherent_attains_bound (Real.sqrt 10 / 4) (by positivity)
  refine ⟨hH, htr, ?_, ?_⟩
  · rw [hpur]; nlinarith
  · intro n hn
    have h := hW n hn
    have hzero : 1 / 3 - (2 * Real.sqrt 10 / 15) * (Real.sqrt 10 / 4) = 0 := by nlinarith
    linarith

/-- **Physical Positivity Window for Depolarized Spin-1 Coherent Operators**:
`ρ_λ = λ |1,1⟩⟨1,1| + (1 - λ) I/3` is positive semidefinite if and only if `-1/2 ≤ λ ≤ 1`.
Combined with `λ ≥ 0` from equality attainment, physical density matrices attain equality
in Theorem 4 if and only if `λ ∈ [0, 1]`. -/
theorem spin1_depol_coherent_psd_iff (lam : ℝ) :
    (∀ ψ : Fin 3 → ℂ,
      0 ≤ (∑ i : Fin 3, ∑ j : Fin 3, star (ψ i) * spin1DepolCoherent lam i j * ψ j).re) ↔
    -(1 / 2 : ℝ) ≤ lam ∧ lam ≤ 1 := by
  have hquad : ∀ ψ : Fin 3 → ℂ,
      (∑ i : Fin 3, ∑ j : Fin 3, star (ψ i) * spin1DepolCoherent lam i j * ψ j).re =
      ((1 + 2 * lam) / 6) * (((ψ 0).re + (ψ 1).im) ^ 2 + ((ψ 0).im - (ψ 1).re) ^ 2) +
      ((1 - lam) / 6) * (((ψ 0).re - (ψ 1).im) ^ 2 + ((ψ 0).im + (ψ 1).re) ^ 2) +
      ((1 - lam) / 3) * ((ψ 2).re ^ 2 + (ψ 2).im ^ 2) := by
    intro ψ
    simp only [Fin.sum_univ_three, spin1DepolCoherent, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im]
    ring
  constructor
  · intro hpsd
    have h1 := hpsd ![1, I, 0]
    have h2 := hpsd ![0, 0, 1]
    rw [hquad] at h1 h2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im] at h1 h2
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩ ψ
    rw [hquad]
    have c1 : 0 ≤ (1 + 2 * lam) / 6 := by linarith
    have c2 : 0 ≤ (1 - lam) / 6 := by linarith
    have c3 : 0 ≤ (1 - lam) / 3 := by linarith
    positivity

private lemma spin1_reconstruct_of_eig
    (R U : Matrix (Fin 3) (Fin 3) ℝ) (ev v w : Fin 3 → ℝ) (Wmin : ℝ)
    (hspec : R = U * Matrix.diagonal ev * Uᵀ)
    (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1)
    (hw_def : w = Uᵀ.mulVec v)
    (hWle : Wmin ≤ 1 / 3)
    (k0 : Fin 3)
    (hμk : spin1A - Wmin - spin1C * ev k0 = (3 / 4) * (1 - 3 * Wmin))
    (hμo : ∀ j : Fin 3, j ≠ k0 → spin1A - Wmin - spin1C * ev j = (1 / 8) * (1 - 3 * Wmin))
    (hwk : w k0 ^ 2 = (5 / 8) * (1 - 3 * Wmin) ^ 2)
    (hwo : ∀ j : Fin 3, j ≠ k0 → w j = 0) :
    ∃ n0 : Fin 3 → ℝ,
      n0 0 ^ 2 + n0 1 ^ 2 + n0 2 ^ 2 = 1 ∧
      let lam : ℝ := (Real.sqrt 10 / 4) * (1 - 3 * Wmin)
      0 ≤ lam ∧
      (∀ i : Fin 3, v i = lam * n0 i) ∧
      (∀ i j : Fin 3,
        R i j =
          (if i = j then 1 / 3 + lam / 6 else 0) - (lam / 2) * n0 i * n0 j) := by
  set κ : ℝ := 1 - 3 * Wmin
  have hκ_nonneg : 0 ≤ κ := by linarith
  set lam : ℝ := (Real.sqrt 10 / 4) * κ
  have hlam_nn : 0 ≤ lam := by positivity
  have hwk_abs : w k0 ^ 2 = lam ^ 2 := by
    have h10 : Real.sqrt 10 ^ 2 = 10 := sqrt10_sq
    dsimp only [lam]
    linear_combination hwk - (κ ^ 2 / 16) * h10
  let sgn : ℝ := if 0 ≤ w k0 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hwk_eq : w k0 = sgn * lam := by
    have habs : |w k0| = lam := by
      rw [← Real.sqrt_sq_eq_abs, hwk_abs, Real.sqrt_sq hlam_nn]
    dsimp [sgn]
    split_ifs with h
    · rw [abs_of_nonneg h] at habs; linarith
    · rw [abs_of_neg (lt_of_not_ge h)] at habs; linarith
  let n0 : Fin 3 → ℝ := fun i => sgn * U i k0
  have hn0_unit : n0 0 ^ 2 + n0 1 ^ 2 + n0 2 ^ 2 = 1 := by
    have hcol : (Uᵀ * U) k0 k0 = 1 := by rw [hUTU]; simp
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at hcol
    dsimp only [n0]
    linear_combination (U 0 k0 ^ 2 + U 1 k0 ^ 2 + U 2 k0 ^ 2) * hsgn_sq + hcol
  have hv_eq : ∀ i : Fin 3, v i = lam * n0 i := by
    intro i
    have hUv : U.mulVec w = v := by
      rw [hw_def, Matrix.mulVec_mulVec, hUUT, Matrix.one_mulVec]
    have hi := congrFun hUv i
    rw [← hi]
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single k0]
    · dsimp only [n0]; rw [hwk_eq]; ring
    · intro j _ hne; rw [hwo j hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hClam : spin1C * lam = (5 / 4) * κ := by
    have h10 : Real.sqrt 10 ^ 2 = 10 := sqrt10_sq
    dsimp only [lam]; unfold spin1C
    linear_combination (κ / 8) * h10
  have hev_k0 : ev k0 = 1 / 3 - lam / 3 := by
    have hC_pos : 0 < spin1C := spin1C_pos
    have htrC := spin1_trace_const
    have hCeq : spin1C * ev k0 = spin1C * (1 / 3 - lam / 3) := by
      have hκdef : κ = 1 - 3 * Wmin := rfl
      linarith only [hμk, hClam, htrC, hκdef]
    exact mul_left_cancel₀ (ne_of_gt hC_pos) hCeq
  have hev_other : ∀ j : Fin 3, j ≠ k0 → ev j = 1 / 3 + lam / 6 := by
    intro j hj
    have hC_pos : 0 < spin1C := spin1C_pos
    have htrC := spin1_trace_const
    have hCeq : spin1C * ev j = spin1C * (1 / 3 + lam / 6) := by
      have hκdef : κ = 1 - 3 * Wmin := rfl
      have hμj := hμo j hj
      linarith only [hμj, hClam, htrC, hκdef]
    exact mul_left_cancel₀ (ne_of_gt hC_pos) hCeq
  have hR_eq : ∀ i j : Fin 3,
      R i j = (if i = j then 1 / 3 + lam / 6 else 0) - (lam / 2) * n0 i * n0 j := by
    intro i j
    have hRij : R i j = ∑ r : Fin 3, U i r * ev r * U j r := by
      have h := congrFun (congrFun hspec i) j
      rw [h]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single r]
      · simp [mul_assoc]
      · intro s _ hs; simp [hs]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hUUT_ij : ∑ r : Fin 3, U i r * U j r = if i = j then 1 else 0 := by
      have h := congrFun (congrFun hUUT i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
    have hsplit : ∀ r : Fin 3,
        U i r * ev r * U j r =
        (1 / 3 + lam / 6) * (U i r * U j r) -
        (if r = k0 then (lam / 2) * (U i r * U j r) else 0) := by
      intro r
      by_cases hr : r = k0
      · subst hr; rw [hev_k0]; simp; ring
      · rw [hev_other r hr]; simp [hr]; ring
    rw [hRij]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hUUT_ij, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    dsimp only [n0]
    have hmul_sgn : (lam / 2) * (sgn * U i k0) * (sgn * U j k0) = (lam / 2) * (U i k0 * U j k0) := by
      linear_combination (lam / 2) * U i k0 * U j k0 * hsgn_sq
    rw [hmul_sgn]
    split_ifs <;> ring
  exact ⟨n0, hn0_unit, hlam_nn, hv_eq, hR_eq⟩

private lemma spin1_equality_of_eig
    (R U : Matrix (Fin 3) (Fin 3) ℝ) (ev v w μ : Fin 3 → ℝ) (Wmin : ℝ)
    (hspec : R = U * Matrix.diagonal ev * Uᵀ)
    (hUTU : Uᵀ * U = 1) (hUUT : U * Uᵀ = 1)
    (hw_def : w = Uᵀ.mulVec v)
    (hμ_def : ∀ k : Fin 3, μ k = spin1A - Wmin - spin1C * ev k)
    (hWle : Wmin ≤ 1 / 3)
    (hμ_sum : μ 0 + μ 1 + μ 2 = 1 - 3 * Wmin)
    (hW_eig : ∀ y : Fin 3 → ℝ, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 →
      0 ≤ μ 0 * y 0 ^ 2 + μ 1 * y 1 ^ 2 + μ 2 * y 2 ^ 2 +
          spin1B * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2))
    (heq_μ : (2 / 5) * (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 - (1 - 3 * Wmin) ^ 2 / 3) +
      (1 / 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) = (5 / 12) * (1 - 3 * Wmin) ^ 2) :
    ∃ n0 : Fin 3 → ℝ,
      n0 0 ^ 2 + n0 1 ^ 2 + n0 2 ^ 2 = 1 ∧
      let lam : ℝ := (Real.sqrt 10 / 4) * (1 - 3 * Wmin)
      0 ≤ lam ∧
      (∀ i : Fin 3, v i = lam * n0 i) ∧
      (∀ i j : Fin 3,
        R i j =
          (if i = j then 1 / 3 + lam / 6 else 0) - (lam / 2) * n0 i * n0 j) := by
  have hreconstruct : ∀ k0 : Fin 3,
      μ k0 = (3 / 4) * (1 - 3 * Wmin) →
      (∀ j : Fin 3, j ≠ k0 → μ j = (1 / 8) * (1 - 3 * Wmin)) →
      w k0 ^ 2 = (5 / 8) * (1 - 3 * Wmin) ^ 2 →
      (∀ j : Fin 3, j ≠ k0 → w j = 0) →
      ∃ n0 : Fin 3 → ℝ,
        n0 0 ^ 2 + n0 1 ^ 2 + n0 2 ^ 2 = 1 ∧
        let lam : ℝ := (Real.sqrt 10 / 4) * (1 - 3 * Wmin)
        0 ≤ lam ∧
        (∀ i : Fin 3, v i = lam * n0 i) ∧
        (∀ i j : Fin 3,
          R i j =
            (if i = j then 1 / 3 + lam / 6 else 0) - (lam / 2) * n0 i * n0 j) := by
    intro k0 hμk hμo hwk hwo
    exact spin1_reconstruct_of_eig R U ev v w Wmin hspec hUTU hUUT hw_def hWle k0
      (by rw [← hμ_def k0]; exact hμk)
      (fun j hj => by rw [← hμ_def j]; exact hμo j hj)
      hwk hwo
  set κ : ℝ := 1 - 3 * Wmin
  have hκ_nonneg : 0 ≤ κ := by linarith
  by_cases hκ0 : κ = 0
  · have hμ0_nn : 0 ≤ μ 0 := by
      have h1 := hW_eig ![1, 0, 0] (by norm_num)
      have h2 := hW_eig ![-1, 0, 0] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      linarith
    have hμ1_nn : 0 ≤ μ 1 := by
      have h1 := hW_eig ![0, 1, 0] (by norm_num)
      have h2 := hW_eig ![0, -1, 0] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      linarith
    have hμ2_nn : 0 ≤ μ 2 := by
      have h1 := hW_eig ![0, 0, 1] (by norm_num)
      have h2 := hW_eig ![0, 0, -1] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
      linarith
    have hμ0 : μ 0 = 0 := by linarith
    have hμ1 : μ 1 = 0 := by linarith
    have hμ2 : μ 2 = 0 := by linarith
    have hw_zero : ∀ k : Fin 3, w k = 0 := by
      have hw0 : w 0 = 0 := by
        have h1 := hW_eig ![1, 0, 0] (by norm_num)
        have h2 := hW_eig ![-1, 0, 0] (by norm_num)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
        have hmul : spin1B * w 0 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt spin1B_pos)
      have hw1 : w 1 = 0 := by
        have h1 := hW_eig ![0, 1, 0] (by norm_num)
        have h2 := hW_eig ![0, -1, 0] (by norm_num)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
        have hmul : spin1B * w 1 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt spin1B_pos)
      have hw2 : w 2 = 0 := by
        have h1 := hW_eig ![0, 0, 1] (by norm_num)
        have h2 := hW_eig ![0, 0, -1] (by norm_num)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
        have hmul : spin1B * w 2 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt spin1B_pos)
      intro k; fin_cases k <;> assumption
    exact hreconstruct 2 (by rw [hμ2, hκ0]; ring)
      (fun j _ => by fin_cases j <;> simp [hμ0, hμ1, hμ2, hκ0])
      (by rw [hw_zero 2, hκ0]; ring)
      (fun j _ => hw_zero j)
  · have hκ_pos : 0 < κ := lt_of_le_of_ne hκ_nonneg (Ne.symm hκ0)
    have hnorm_eq :
        1 / 5 + (2 / 5) * ((μ 0 / κ) ^ 2 + (μ 1 / κ) ^ 2 + (μ 2 / κ) ^ 2) +
        (1 / 2) * ((w 0 / κ) ^ 2 + (w 1 / κ) ^ 2 + (w 2 / κ) ^ 2) = 3 / 4 := by
      have h2 : κ ^ 2 * (1 / 5 + (2 / 5) * ((μ 0 / κ) ^ 2 + (μ 1 / κ) ^ 2 + (μ 2 / κ) ^ 2) +
          (1 / 2) * ((w 0 / κ) ^ 2 + (w 1 / κ) ^ 2 + (w 2 / κ) ^ 2) - 3 / 4) = 0 := by
        have hident :
            κ ^ 2 * (1 / 5 + (2 / 5) * ((μ 0 / κ) ^ 2 + (μ 1 / κ) ^ 2 + (μ 2 / κ) ^ 2) +
              (1 / 2) * ((w 0 / κ) ^ 2 + (w 1 / κ) ^ 2 + (w 2 / κ) ^ 2) - 1 / 3) =
            (2 / 5) * (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 - κ ^ 2 / 3) +
            (1 / 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
          field_simp [ne_of_gt hκ_pos]; ring
        linarith
      have h3 := (mul_eq_zero.mp h2).resolve_left (ne_of_gt (sq_pos_of_pos hκ_pos))
      linarith
    have hscaled_sum : μ 0 / κ + μ 1 / κ + μ 2 / κ = 1 := by
      field_simp [ne_of_gt hκ_pos]; exact hμ_sum
    have hscaled_W : ∀ y : Fin 3 → ℝ, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 →
        0 ≤ (μ 0 / κ) * y 0 ^ 2 + (μ 1 / κ) * y 1 ^ 2 + (μ 2 / κ) * y 2 ^ 2 +
            (1 / Real.sqrt 2) * ((w 0 / κ) * y 0 + (w 1 / κ) * y 1 + (w 2 / κ) * y 2) := by
      intro y hy
      have h := hW_eig y hy
      have hdiv : 0 ≤ ((μ 0 * y 0 ^ 2 + μ 1 * y 1 ^ 2 + μ 2 * y 2 ^ 2 +
          (1 / Real.sqrt 2) * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2)) / κ) :=
        div_nonneg (by simpa [spin1B] using h) (le_of_lt hκ_pos)
      have hrew : (μ 0 * y 0 ^ 2 + μ 1 * y 1 ^ 2 + μ 2 * y 2 ^ 2 +
          (1 / Real.sqrt 2) * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2)) / κ =
          (μ 0 / κ) * y 0 ^ 2 + (μ 1 / κ) * y 1 ^ 2 + (μ 2 / κ) * y 2 ^ 2 +
          (1 / Real.sqrt 2) * ((w 0 / κ) * y 0 + (w 1 / κ) * y 1 + (w 2 / κ) * y 2) := by
        field_simp [ne_of_gt hκ_pos]
      linarith
    have hperm_eq : ∀ i0 i1 i2 : Fin 3,
        i0 ≠ i1 → i0 ≠ i2 → i1 ≠ i2 →
        μ i0 / κ ≤ μ i1 / κ → μ i1 / κ ≤ μ i2 / κ →
        μ i0 / κ + μ i1 / κ + μ i2 / κ = 1 →
        (μ i0 / κ) ^ 2 + (μ i1 / κ) ^ 2 + (μ i2 / κ) ^ 2 =
          (μ 0 / κ) ^ 2 + (μ 1 / κ) ^ 2 + (μ 2 / κ) ^ 2 →
        (w i0 / κ) ^ 2 + (w i1 / κ) ^ 2 + (w i2 / κ) ^ 2 =
          (w 0 / κ) ^ 2 + (w 1 / κ) ^ 2 + (w 2 / κ) ^ 2 →
        (∀ y : Fin 3 → ℝ, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 →
          0 ≤ (μ i0 / κ) * y 0 ^ 2 + (μ i1 / κ) * y 1 ^ 2 + (μ i2 / κ) * y 2 ^ 2 +
              (1 / Real.sqrt 2) * ((w i0 / κ) * y 0 + (w i1 / κ) * y 1 + (w i2 / κ) * y 2)) →
        ∃ n0 : Fin 3 → ℝ,
          n0 0 ^ 2 + n0 1 ^ 2 + n0 2 ^ 2 = 1 ∧
          let lam : ℝ := (Real.sqrt 10 / 4) * κ
          0 ≤ lam ∧
          (∀ i : Fin 3, v i = lam * n0 i) ∧
          (∀ i j : Fin 3,
            R i j =
              (if i = j then 1 / 3 + lam / 6 else 0) - (lam / 2) * n0 i * n0 j) := by
      intro i0 i1 i2 h01 h02 h12 hle01 hle12 hsum hsq1 hsq2 hWp
      have heq_p :
          1 / 5 + (2 / 5) * ((μ i0 / κ) ^ 2 + (μ i1 / κ) ^ 2 + (μ i2 / κ) ^ 2) +
          (1 / 2) * ((w i0 / κ) ^ 2 + (w i1 / κ) ^ 2 + (w i2 / κ) ^ 2) = 3 / 4 := by
        rw [hsq1, hsq2]; exact hnorm_eq
      obtain ⟨hm0, hm1, hm2, hw0, hw1, hw2⟩ :=
        (spin1_diag_equality_iff hle01 hle12 hsum hWp).mp heq_p
      have hne : κ ≠ 0 := ne_of_gt hκ_pos
      have hμ_i2 : μ i2 = (3 / 4) * κ := by rw [div_eq_iff hne] at hm2; exact hm2
      have hμ_i0 : μ i0 = (1 / 8) * κ := by rw [div_eq_iff hne] at hm0; exact hm0
      have hμ_i1 : μ i1 = (1 / 8) * κ := by rw [div_eq_iff hne] at hm1; exact hm1
      have hw_i0 : w i0 = 0 := (div_eq_zero_iff.mp hw0).resolve_right hne
      have hw_i1 : w i1 = 0 := (div_eq_zero_iff.mp hw1).resolve_right hne
      have hw_i2 : w i2 ^ 2 = (5 / 8) * κ ^ 2 := by
        rw [div_pow, div_eq_iff (ne_of_gt (sq_pos_of_pos hκ_pos))] at hw2; exact hw2
      have hcover : ∀ j : Fin 3, j ≠ i2 → j = i0 ∨ j = i1 := by
        have h3 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ j : Fin 3, j ≠ c → j = a ∨ j = b := by
          decide
        exact h3 i0 i1 i2 h01 h02 h12
      exact hreconstruct i2 hμ_i2
        (fun j hj => by rcases hcover j hj with rfl | rfl; exact hμ_i0; exact hμ_i1)
        hw_i2
        (fun j hj => by rcases hcover j hj with rfl | rfl; exact hw_i0; exact hw_i1)
    rcases le_total (μ 0 / κ) (μ 1 / κ) with h01 | h10
    · rcases le_total (μ 1 / κ) (μ 2 / κ) with h12 | h21
      · exact hperm_eq 0 1 2 (by decide) (by decide) (by decide) h01 h12 hscaled_sum rfl rfl hscaled_W
      · rcases le_total (μ 0 / κ) (μ 2 / κ) with h02 | h20
        · exact hperm_eq 0 2 1 (by decide) (by decide) (by decide) h02 h21 (by linarith) (by ring) (by ring) fun y hy => by
            have h := hscaled_W ![y 0, y 2, y 1] (by simp; linarith)
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
        · exact hperm_eq 2 0 1 (by decide) (by decide) (by decide) h20 h01 (by linarith) (by ring) (by ring) fun y hy => by
            have h := hscaled_W ![y 1, y 2, y 0] (by simp; linarith)
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
    · rcases le_total (μ 0 / κ) (μ 2 / κ) with h02 | h20
      · exact hperm_eq 1 0 2 (by decide) (by decide) (by decide) h10 h02 (by linarith) (by ring) (by ring) fun y hy => by
          have h := hscaled_W ![y 1, y 0, y 2] (by simp; linarith)
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
      · rcases le_total (μ 1 / κ) (μ 2 / κ) with h12 | h21
        · exact hperm_eq 1 2 0 (by decide) (by decide) (by decide) h12 h20 (by linarith) (by ring) (by ring) fun y hy => by
            have h := hscaled_W ![y 2, y 0, y 1] (by simp; linarith)
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith
        · exact hperm_eq 2 1 0 (by decide) (by decide) (by decide) h21 h10 (by linarith) (by ring) (by ring) fun y hy => by
            have h := hscaled_W ![y 2, y 1, y 0] (by simp; linarith)
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h; linarith

/-- **Full Matrix-Level Equality Characterization of Theorem 4**:
Any trace-one Hermitian operator `ρ` on `ℂ³` with `W_ρ(n) ≥ W_min` (`W_min ≤ 1/3`) that
attains equality `Tr(ρ²) - 1/3 = (5/12)(1 - 3 W_min)²` is uniquely a rotated depolarized
spin-1 coherent operator `ρ_λ(n₀) = λ |1,1⟩_{n₀}⟨1,1| + (1 - λ) I/3` with
`λ = (√10 / 4)(1 - 3 W_min) ≥ 0` and unit axis `n₀ ∈ S²`, characterized uniquely by
`dipoleVec ρ = λ n₀` and `realPart3 ρ = (1/3 + λ/6) I - (λ/2) n₀ n₀ᵀ`. -/
theorem spin1_wigner_bounded_equality_implies {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hH : ρ.IsHermitian) (htr : Matrix.trace ρ = 1)
    {Wmin : ℝ} (hWle : Wmin ≤ 1 / 3)
    (hW : ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → Wmin ≤ spin1Wigner ρ n)
    (heq : spin1Purity ρ - 1 / 3 = (5 / 12) * (1 - 3 * Wmin) ^ 2) :
    ∃ n0 : Fin 3 → ℝ,
      n0 0 ^ 2 + n0 1 ^ 2 + n0 2 ^ 2 = 1 ∧
      let lam : ℝ := (Real.sqrt 10 / 4) * (1 - 3 * Wmin)
      0 ≤ lam ∧
      (∀ i : Fin 3, dipoleVec ρ i = lam * n0 i) ∧
      (∀ i j : Fin 3,
        realPart3 ρ i j =
          (if i = j then 1 / 3 + lam / 6 else 0) - (lam / 2) * n0 i * n0 j) := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := realPart3 ρ
  have hRH : R.IsHermitian := realPart3_isHermitian hH
  have hRtr : Matrix.trace R = 1 := by
    have h := congrArg Complex.re htr
    simpa [R, realPart3, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using h
  let U : Matrix (Fin 3) (Fin 3) ℝ := (hRH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  let ev : Fin 3 → ℝ := hRH.eigenvalues
  have hspec : R = U * Matrix.diagonal ev * Uᵀ := by
    have h := hRH.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUTU : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hRH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUUT : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hRH.eigenvectorUnitary.prop
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let v : Fin 3 → ℝ := dipoleVec ρ
  let w : Fin 3 → ℝ := Uᵀ.mulVec v
  have hev_sum : ev 0 + ev 1 + ev 2 = 1 := by
    have htr_eq : Matrix.trace R = Matrix.trace (Matrix.diagonal ev) := by
      rw [hspec, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul]
    rw [hRtr] at htr_eq
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr_eq.symm
  have hR2_eq : (∑ i : Fin 3, ∑ j : Fin 3, (R i j) ^ 2) = ev 0 ^ 2 + ev 1 ^ 2 + ev 2 ^ 2 := by
    have hRR : Matrix.trace (R * R) = ∑ i : Fin 3, ∑ j : Fin 3, (R i j) ^ 2 := by
      have hsym : ∀ i j, R j i = R i j := fun i j => by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hRH i) j
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j]; ring
    have hdiag : Matrix.trace (R * R) = Matrix.trace (Matrix.diagonal ev * Matrix.diagonal ev) := by
      calc
        Matrix.trace (R * R)
            = Matrix.trace ((U * Matrix.diagonal ev * Uᵀ) * (U * Matrix.diagonal ev * Uᵀ)) := by
              rw [hspec]
        _ = Matrix.trace (U * (Matrix.diagonal ev * (Uᵀ * U) * Matrix.diagonal ev) * Uᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.trace (Matrix.diagonal ev * Matrix.diagonal ev) := by
              rw [hUTU, Matrix.mul_one, Matrix.trace_mul_cycle, hUTU, Matrix.one_mul]
    rw [← hRR, hdiag]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul_diagonal, Fin.sum_univ_three, sq]
  have hw_norm : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    have hdot : dotProduct w w = dotProduct v v := by
      dsimp [w]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUUT,
          Matrix.one_mulVec]
    simpa [dotProduct, Fin.sum_univ_three, sq] using hdot
  let μ : Fin 3 → ℝ := fun k => spin1A - Wmin - spin1C * ev k
  have hW_eig : ∀ y : Fin 3 → ℝ, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 →
      0 ≤ μ 0 * y 0 ^ 2 + μ 1 * y 1 ^ 2 + μ 2 * y 2 ^ 2 +
          spin1B * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2) := by
    intro y hy
    let n : Fin 3 → ℝ := U.mulVec y
    have hn_unit : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
      have hdot : dotProduct n n = dotProduct y y := by
        dsimp [n]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hUTU,
            Matrix.one_mulVec]
      simpa [dotProduct, Fin.sum_univ_three, sq] using hdot.trans (by
        simpa [dotProduct, Fin.sum_univ_three, sq] using hy)
    have hWn := hW n hn_unit
    rw [spin1_matrix_wigner_eq hH htr n] at hWn
    have hnv : n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = w 0 * y 0 + w 1 * y 1 + w 2 * y 2 := by
      have h1 : dotProduct n v = dotProduct w y := by
        dsimp [n, w]
        rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simpa [dotProduct, Fin.sum_univ_three] using h1
    have hnRn : (∑ i : Fin 3, ∑ j : Fin 3, n i * R i j * n j) =
        ev 0 * y 0 ^ 2 + ev 1 * y 1 ^ 2 + ev 2 * y 2 ^ 2 := by
      have h1 : (∑ i : Fin 3, ∑ j : Fin 3, n i * R i j * n j) = dotProduct n (R.mulVec n) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
      have hRU : R * U = U * Matrix.diagonal ev := by
        rw [hspec, Matrix.mul_assoc, hUTU, Matrix.mul_one]
      have h2 : dotProduct n (R.mulVec n) = dotProduct y ((Matrix.diagonal ev).mulVec y) := by
        dsimp [n]
        rw [Matrix.mulVec_mulVec, hRU, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            Matrix.mulVec_mulVec, hUTU, Matrix.one_mulVec]
      rw [h1, h2]
      simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; ring
    rw [hnv, hnRn] at hWn
    have hrew :
        μ 0 * y 0 ^ 2 + μ 1 * y 1 ^ 2 + μ 2 * y 2 ^ 2 +
        spin1B * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2) =
        (spin1A - Wmin) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) +
        spin1B * (w 0 * y 0 + w 1 * y 1 + w 2 * y 2) -
        spin1C * (ev 0 * y 0 ^ 2 + ev 1 * y 1 ^ 2 + ev 2 * y 2 ^ 2) := by
      dsimp only [μ]; ring
    rw [hrew, hy]
    linarith
  have hμ_sum : μ 0 + μ 1 + μ 2 = 1 - 3 * Wmin := by
    dsimp only [μ]
    linear_combination -spin1C * hev_sum + spin1_trace_const
  have hpurity_μ : spin1Purity ρ - 1 / 3 =
      (2 / 5) * (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 - (1 - 3 * Wmin) ^ 2 / 3) +
      (1 / 2) * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by
    rw [spin1_matrix_purity_eq hH, hR2_eq, ← hw_norm]
    have hC2 := spin1C_sq
    have htrC := spin1_trace_const
    have hev0 : spin1C * ev 0 = spin1A - Wmin - μ 0 := by dsimp [μ]; ring
    have hev1 : spin1C * ev 1 = spin1A - Wmin - μ 1 := by dsimp [μ]; ring
    have hev2 : spin1C * ev 2 = spin1A - Wmin - μ 2 := by dsimp [μ]; ring
    have hsq_id : (5 / 2 : ℝ) * (ev 0 ^ 2 + ev 1 ^ 2 + ev 2 ^ 2 - 1 / 3) =
        (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 - (1 - 3 * Wmin) ^ 2 / 3) := by
      have h1 : (5 / 2 : ℝ) * (ev 0 ^ 2 + ev 1 ^ 2 + ev 2 ^ 2) =
          (spin1C * ev 0) ^ 2 + (spin1C * ev 1) ^ 2 + (spin1C * ev 2) ^ 2 := by
        linear_combination -(ev 0 ^ 2 + ev 1 ^ 2 + ev 2 ^ 2) * hC2
      rw [hev0, hev1, hev2] at h1
      have hlin : 3 * spin1A - 3 * Wmin - (1 - 3 * Wmin) = spin1C := by linarith
      have h2 :
          (spin1A - Wmin - μ 0) ^ 2 + (spin1A - Wmin - μ 1) ^ 2 + (spin1A - Wmin - μ 2) ^ 2 -
            5 / 6 - (μ 0 ^ 2 + μ 1 ^ 2 + μ 2 ^ 2 - (1 - 3 * Wmin) ^ 2 / 3) =
          -2 * (spin1A - Wmin) * (μ 0 + μ 1 + μ 2 - (1 - 3 * Wmin)) +
          (1 / 3) * ((3 * spin1A - 3 * Wmin - (1 - 3 * Wmin)) ^ 2 - 5 / 2) := by ring
      rw [hμ_sum, sub_self, mul_zero, zero_add, hlin, hC2, sub_self, mul_zero] at h2
      linarith
    linarith
  exact spin1_equality_of_eig R U ev v w μ Wmin hspec hUTU hUUT rfl (fun _ => rfl)
    hWle hμ_sum hW_eig (by rw [← hpurity_μ]; exact heq)

/-- **Exact `5/2` Ratio on the Unsaturated Physical Spin-1 Interval**:
On the unsaturated mixed-state interval `W_min ∈ [1/3 - 2√10/15, 1/3)` (where the WB
outradius `r_out^WB(W_min) = √(5/12)(1 - 3 W_min)` has not yet saturated at the pure-state
radius `√(2/3)`), the ratio of ordinary WB to AWB Hilbert–Schmidt outradii is identically `5/2`,
while for `W_min ∈ [1/3 - √10/3, 1/3 - 2√10/15)` the physical WB outradius saturates at `√(2/3)`. -/
theorem spin1_wb_awb_ratio_exact (Wmin : ℝ)
    (hlo : 1 / 3 - 2 * Real.sqrt 10 / 15 ≤ Wmin) (hhi : Wmin < 1 / 3) :
    let rWB : ℝ := Real.sqrt (5 / 12) * (1 - 3 * Wmin)
    let rAWB : ℝ := Real.sqrt (2 / 3) * ((1 / 3 - Wmin) / (1 / 3 - (1 / 3 - Real.sqrt 10 / 3)))
    rWB ≤ Real.sqrt (2 / 3) ∧ rWB / rAWB = 5 / 2 := by
  intro rWB rAWB
  have h10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have h10_sq : Real.sqrt 10 ^ 2 = 10 := sqrt10_sq
  have hκ_pos : 0 < 1 - 3 * Wmin := by linarith
  have hrWB_le : rWB ≤ Real.sqrt (2 / 3) := by
    have hsq : rWB ^ 2 ≤ (Real.sqrt (2 / 3)) ^ 2 := by
      dsimp [rWB]
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
      have hle : 1 - 3 * Wmin ≤ 2 * Real.sqrt 10 / 5 := by linarith
      have hsq1 : (1 - 3 * Wmin) ^ 2 ≤ (2 * Real.sqrt 10 / 5) ^ 2 :=
        (sq_le_sq₀ (le_of_lt hκ_pos) (by positivity)).mpr hle
      nlinarith
    exact (sq_le_sq₀ (by dsimp [rWB]; positivity) (Real.sqrt_nonneg _)).mp hsq
  have hrAWB_pos : 0 < rAWB := by
    dsimp [rAWB]
    have : 0 < 1 / 3 - Wmin := by linarith
    have : 0 < 1 / 3 - (1 / 3 - Real.sqrt 10 / 3) := by linarith
    positivity
  have hratio : rWB / rAWB = 5 / 2 := by
    rw [div_eq_iff (ne_of_gt hrAWB_pos)]
    have hsq : rWB ^ 2 = ((5 / 2 : ℝ) * rAWB) ^ 2 := by
      dsimp only [rWB, rAWB]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num),
          div_pow, div_pow]
      have hden : (1 / 3 - (1 / 3 - Real.sqrt 10 / 3)) ^ 2 = 10 / 9 := by nlinarith only [h10_sq]
      rw [hden]
      ring
    have hnn1 : 0 ≤ rWB := by dsimp [rWB]; positivity
    have hnn2 : 0 ≤ (5 / 2 : ℝ) * rAWB := by positivity
    nlinarith [(sq_eq_sq₀ hnn1 hnn2).mp hsq]
  exact ⟨hrWB_le, hratio⟩

end SpinWignerPurityBounds
