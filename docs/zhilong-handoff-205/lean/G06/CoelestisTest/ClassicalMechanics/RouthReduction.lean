import Coelestis.ClassicalMechanics.RouthReduction

/-!
Tests for `Coelestis.ClassicalMechanics.RouthReduction` (catalogue id CM-24).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics

/-- Known answer: for `L = w²/2` on `ℝ × ℝ × ℝ` and `p = 3`, `Y = 3`, the Routhian is `-9/2`. -/
example : generalRouthian (fun x : ℝ × ℝ × ℝ => x.2.2 ^ 2 / 2)
    ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (fun _ => 3) (0, 0) = -9 / 2 := by
  norm_num [generalRouthian]

/-- The omitted term changes the force: the two derivatives at `q = 1` differ. -/
example : ¬ HasDerivAt (fun q : ℝ => 1 / 2 * q ^ 2 * ((q ^ 2)⁻¹) ^ 2) 1 1 := by
  intro h
  have := h.unique restricted_lagrangian_wrong_force.2.2
  norm_num at this

end Coelestis.ClassicalMechanics.Test
