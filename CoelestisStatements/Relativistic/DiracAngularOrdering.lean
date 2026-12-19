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
  sorry

end Coelestis.Relativistic
