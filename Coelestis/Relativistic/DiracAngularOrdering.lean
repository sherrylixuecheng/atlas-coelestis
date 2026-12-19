import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RQ-14 · Angular ordering of the exact Dirac–Coulomb energy formula

Assume the positive-energy Sommerfeld expression and a subcritical
coupling `0<a<k₁<k₂≤n`. Rationalizing the angular quantum defect
shows that the lower total angular quantum number is more strongly
bound at fixed principal quantum number. This concerns the formula,
with the physical spectrum of the Dirac operator outside scope.
-/
namespace Coelestis.Relativistic

open Real

/-- Dirac–Coulomb positive energy divided by the rest energy. -/
noncomputable def diracEnergyRatio (a n k : ℝ) : ℝ :=
  1 / sqrt (1 + (a / (n - k + sqrt (k ^ 2 - a ^ 2))) ^ 2)

/-- Within one principal shell the Dirac formula strictly increases with k. -/
theorem dirac_angular_order {a n k₁ k₂ : ℝ} (ha : 0 < a)
    (ha₁ : a < k₁) (h₁₂ : k₁ < k₂) (h₂n : k₂ ≤ n) :
    diracEnergyRatio a n k₁ < diracEnergyRatio a n k₂ := by
  have hk₁ : 0 < k₁ := ha.trans ha₁
  have hk₂ : 0 < k₂ := hk₁.trans h₁₂
  have hs₁ : 0 < k₁ ^ 2 - a ^ 2 := by nlinarith [mul_pos (sub_pos.mpr ha₁) (add_pos hk₁ ha)]
  have hs₂ : 0 < k₂ ^ 2 - a ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr (ha₁.trans h₁₂)) (add_pos hk₂ ha)]
  let s₁ := sqrt (k₁ ^ 2 - a ^ 2)
  let s₂ := sqrt (k₂ ^ 2 - a ^ 2)
  have hPos₁ : 0 < s₁ := sqrt_pos.mpr hs₁
  have hPos₂ : 0 < s₂ := sqrt_pos.mpr hs₂
  have hsq₁ : s₁ ^ 2 = k₁ ^ 2 - a ^ 2 := sq_sqrt hs₁.le
  have hsq₂ : s₂ ^ 2 = k₂ ^ 2 - a ^ 2 := sq_sqrt hs₂.le
  have hsOrder : s₁ < s₂ := sqrt_lt_sqrt hs₁.le (by
    nlinarith [mul_pos (sub_pos.mpr h₁₂) (add_pos hk₂ hk₁)])
  have hK₁ := add_pos hk₁ hPos₁
  have hK₂ := add_pos hk₂ hPos₂
  have hRat₁ : k₁ - s₁ = a ^ 2 / (k₁ + s₁) := by
    apply (eq_div_iff hK₁.ne').2
    nlinarith
  have hRat₂ : k₂ - s₂ = a ^ 2 / (k₂ + s₂) := by
    apply (eq_div_iff hK₂.ne').2
    nlinarith
  have hDefect : k₂ - s₂ < k₁ - s₁ := by
    rw [hRat₁, hRat₂]
    exact div_lt_div_of_pos_left (sq_pos_of_pos ha) hK₁ (add_lt_add h₁₂ hsOrder)
  have hD₁ : 0 < n - k₁ + s₁ := by linarith
  have hD₂ : 0 < n - k₂ + s₂ := by linarith
  have hp₁ := div_pos ha hD₁
  have hp₂ := div_pos ha hD₂
  have hRatio : a / (n - k₂ + s₂) < a / (n - k₁ + s₁) := by
    exact div_lt_div_of_pos_left ha hD₁ (by linarith only [hDefect])
  unfold diracEnergyRatio
  change 1 / sqrt (1 + (a / (n - k₁ + s₁)) ^ 2) <
    1 / sqrt (1 + (a / (n - k₂ + s₂)) ^ 2)
  apply one_div_lt_one_div_of_lt (sqrt_pos.mpr (by positivity))
  apply sqrt_lt_sqrt (by positivity)
  nlinarith [mul_pos (sub_pos.mpr hRatio) (add_pos hp₁ hp₂)]

end Coelestis.Relativistic
