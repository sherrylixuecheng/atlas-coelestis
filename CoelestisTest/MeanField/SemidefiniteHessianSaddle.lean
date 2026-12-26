import Coelestis.MeanField.SemidefiniteHessianSaddle
import Mathlib.Tactic.NormNum

/-! Draft author: Claude Opus 5.6. Unbuilt. -/

/-! # MF-07: known values at the reference and at both spins turned by a right angle. -/

set_option autoImplicit false

namespace CoelestisTest.MeanField

open Coelestis.MeanField

example : twoSpinEnergy 0 0 = 0 := by norm_num [twoSpinEnergy]

example : twoSpinEnergy (Real.pi / 2) (Real.pi / 2) = -1 := by
  norm_num [twoSpinEnergy]

/-- Turning only one spin raises the energy. -/
example : twoSpinEnergy (Real.pi / 2) 0 = 1 := by norm_num [twoSpinEnergy]

example : HasDerivAt (twoSpinSlope 1 (-1)) ((1 - -1) ^ 2) 0 := twoSpinSlope_hasDerivAt_zero 1 (-1)

example : ∃ θ : ℝ, 0 < θ ∧ θ < 1 / 100 ∧ twoSpinEnergy θ θ < twoSpinEnergy 0 0 :=
  twoSpinEnergy_not_local_min (by norm_num)

end CoelestisTest.MeanField
