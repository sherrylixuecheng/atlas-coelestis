import Coelestis.Relativistic.DiracCoulombCircular

/-!
# Tests for RQ-03 · a 2p₃/₂ instance

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Relativistic

open Coelestis.Relativistic

/-- With `Zα = 6/5` and `k = 2` the square root is `8/5`, so the energy is `4/5` of the rest
energy. This coupling exceeds the bound `Zα < 1` of the `k = 1` state. -/
example : circularEnergy 1 1 2 (6 / 5) = 4 / 5 := by
  have h : circularGamma 2 (6 / 5) = 8 / 5 := by
    unfold circularGamma
    rw [show (2 : ℝ) ^ 2 - (6 / 5) ^ 2 = (8 / 5) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [circularEnergy, h]
  norm_num

/-- The corresponding functions solve the radial system with `κ = -2`. -/
example : IsRadialDiracSolution 1 1 1 (circularEnergy 1 1 2 (6 / 5)) (-2)
    (radialCoulombPotential 1 1 (6 / 5)) (circularLarge 1 1 1 2 (6 / 5))
    (circularSmall 1 1 1 2 (6 / 5)) :=
  diracCoulomb_circular_solves one_pos (by norm_num) (by norm_num)

end CoelestisTest.Relativistic
