import Coelestis.AMOPhysics.GPStationarySign

/-! AM-47 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.AMOPhysics.Test

-- Known answer: both signs of the constant value 2 give the same local density.
example : gpRepulsiveDensity 3 2 (-2) (-1) = 29 ∧ gpRepulsiveDensity 3 2 2 1 = 29 := by
  constructor <;> norm_num [gpRepulsiveDensity]

-- Non-vacuity: the sign-flip witness exists at the repulsive coupling g = 2.
example : ∃ u v : ℝ → ℝ, (∀ x, 0 < u x) ∧ (∫ x, u x ^ 2) = 1 ∧ v ≠ u := by
  obtain ⟨u, _, v, _, _, _, _, _, hPos, _, _, _, _, _, _, _, _, _, _, _, _, hNorm, _, hNe⟩ :=
    gp_sign_flip_equal_energy 2
  exact ⟨u, v, hPos, hNorm, hNe⟩

end Coelestis.AMOPhysics.Test
