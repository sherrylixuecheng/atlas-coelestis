import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schwarzschild lapse in isotropic and areal radius

The selected algebraic identity fixes the nonnegative mass and positive isotropic
radius. It writes the square of the isotropic lapse using the specified areal radius.
See PORTING.md for the upstream release and extraction details.
-/

namespace Physics.Gravity.TwoRulesGiveSchwarzschild

theorem N_sq_schwarzschild (M ρ : ℝ) (hρ : 0 < ρ) (hM : 0 ≤ M) :
    ((1 - M / (2 * ρ)) / (1 + M / (2 * ρ))) ^ 2
      = 1 - 2 * M / (ρ * (1 + M / (2 * ρ)) ^ 2) := by
  have h1 : 1 + M / (2 * ρ) ≠ 0 := by positivity
  have h2 : 2 * ρ + M ≠ 0 := by positivity
  have h3 : ρ ≠ 0 := hρ.ne'
  field_simp
  ring

end Physics.Gravity.TwoRulesGiveSchwarzschild
