import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Planar Ginzburg–Landau square completion (CD-47)

In units where the gradient term has coefficient κ⁻², the thermodynamic
critical field contributes the linear magnetic term −√2 A′. The Gibbs energy
density plus √2 times the derivative of A f² is the sum of two squares and
(κ⁻² − 2) f′². Consequently the corrected density is nonnegative on the
type-I side. On the first-order critical equations it has the sign of
κ⁻² − 2 wherever f′ is nonzero. The interface variational problem on the
whole line and its minimizing profiles are outside this calculation.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Gibbs energy density of the one-dimensional planar model at the critical field. -/
noncomputable def glPlanarDensity (κ f df A dA : ℝ) : ℝ :=
  (κ ^ 2)⁻¹ * df ^ 2 + dA ^ 2 - Real.sqrt 2 * dA +
    (1 - f ^ 2) ^ 2 / 2 + A ^ 2 * f ^ 2

/-- Square completion with the explicit total derivative of `√2 A f²`. -/
theorem glPlanarDensity_bogomolny (κ f df A dA : ℝ) :
    glPlanarDensity κ f df A dA + Real.sqrt 2 * (dA * f ^ 2 + 2 * A * f * df) =
      (dA - (1 - f ^ 2) / Real.sqrt 2) ^ 2 +
      (Real.sqrt 2 * df + A * f) ^ 2 + ((κ ^ 2)⁻¹ - 2) * df ^ 2 := by
  have hRoot : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hRootNe : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hDiv : (1 - f ^ 2) / Real.sqrt 2 = Real.sqrt 2 * (1 - f ^ 2) / 2 := by
    apply (div_eq_iff hRootNe).2
    linear_combination (f ^ 2 - 1) / 2 * hRoot
  unfold glPlanarDensity
  rw [hDiv]
  linear_combination -(df ^ 2 + (1 - f ^ 2) ^ 2 / 4) * hRoot

/-- The corrected density of a nonstationary first-order profile is positive,
zero or negative as κ crosses its critical value. -/
theorem glPlanarDensity_bps_sign (κ f df A dA : ℝ)
    (hκ : 0 < κ) (hdf : df ≠ 0)
    (hMagnetic : dA = (1 - f ^ 2) / Real.sqrt 2)
    (hGradient : Real.sqrt 2 * df + A * f = 0) :
    let density := glPlanarDensity κ f df A dA +
      Real.sqrt 2 * (dA * f ^ 2 + 2 * A * f * df)
    (0 < density ↔ κ < 1 / Real.sqrt 2) ∧
      (density = 0 ↔ κ = 1 / Real.sqrt 2) ∧
      (density < 0 ↔ 1 / Real.sqrt 2 < κ) := by
  dsimp only
  rw [glPlanarDensity_bogomolny, sub_eq_zero.mpr hMagnetic, hGradient]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  have hGradPos : 0 < df ^ 2 := sq_pos_of_ne_zero hdf
  have hSqPos : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hCritical : 0 < 1 / Real.sqrt 2 := by positivity
  have hCriticalSq : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hCompare (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : x ^ 2 < y ^ 2 ↔ x < y := by
    constructor
    · intro h
      by_contra! hle
      exact (not_lt_of_ge (by gcongr : y ^ 2 ≤ x ^ 2)) h
    · intro h
      nlinarith [mul_pos (sub_pos.2 h) (add_pos hx hy)]
  have hPos : 0 < (κ ^ 2)⁻¹ - 2 ↔ κ < 1 / Real.sqrt 2 := by
    rw [sub_pos, inv_eq_one_div, lt_div_iff₀ hSqPos, ← hCompare κ _ hκ hCritical, hCriticalSq]
    constructor <;> intro h <;> linarith
  have hNeg : (κ ^ 2)⁻¹ - 2 < 0 ↔ 1 / Real.sqrt 2 < κ := by
    rw [sub_neg, inv_eq_one_div, div_lt_iff₀ hSqPos, ← hCompare _ κ hCritical hκ, hCriticalSq]
    constructor <;> intro h <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_pos_iff_of_pos_right hGradPos).trans hPos
  · rw [mul_eq_zero, or_iff_left hGradPos.ne']
    exact ⟨fun h => le_antisymm
      (le_of_not_gt fun hl => (hNeg.mpr hl).ne h)
      (le_of_not_gt fun hl => (hPos.mpr hl).ne' h),
      fun h => le_antisymm
        (le_of_not_gt fun hl => (hPos.mp hl).ne h)
        (le_of_not_gt fun hl => (hNeg.mp hl).ne' h)⟩
  · rw [← hNeg]
    simpa using (mul_lt_mul_iff_of_pos_right hGradPos :
      ((κ ^ 2)⁻¹ - 2) * df ^ 2 < 0 * df ^ 2 ↔ (κ ^ 2)⁻¹ - 2 < 0)

end Coelestis.CondensedMatter
