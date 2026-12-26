import Coelestis.GeneralRelativity.SphericalYangMillsFieldEquation

/-!
# GR-32 · Tests

The cap is evaluated at the equator; a constant profile `W = 1/2` is a known non-solution.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- The cap solves the field equation at its equator. -/
example : yangMillsResidual 1 0 (1 * Real.sin (Real.pi / 2 / 1)) (Real.cos (Real.pi / 2 / 1))
    (-(Real.sin (Real.pi / 2 / 1)) / 1) (-(Real.cos (Real.pi / 2 / 1)) / 1 ^ 2) = 0 :=
  (cap_solves_yangMills one_ne_zero (by simp)).2.2

/-- Known answer: the constant profile `W = 1/2` is not a solution. -/
example : yangMillsResidual 1 0 1 (1 / 2) 0 0 = 3 / 8 := by norm_num [yangMillsResidual]

/-- Known answer: the neck energy density is `1/2` for unit radius and coupling. -/
example : 1 / (1 : ℝ) ^ 2 * (fieldStrengthSq (magneticFieldStrength 0 0 1) / 4) = 1 / 2 := by
  rw [magnetic_energy_density_eq]
  norm_num [CFT.EYM.rho]

end CoelestisTest.GeneralRelativity
