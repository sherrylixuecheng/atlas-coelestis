import Coelestis.Elasticity.LameEnergyPositivity

/-!
# Tests for EA-18 · Isotropic energy positivity

1. Known answers: dilatation energy in three dimensions.
2. Two-dimensional case: `lam + mu ≥ 0` is then the exact bulk condition.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.Test

/-- Test 1: `mu = 1`, `lam = -1` gives energy `-3/2` at the unit dilatation in 3D. -/
example : lameStrainEnergy (-1) 1 (fun i j : Fin 3 => if i = j then 1 else 0) = -3 / 2 := by
  rw [lameStrainEnergy_dilatation]
  norm_num

/-- Test 2: in two dimensions the clamped-problem conditions do give positivity. -/
example (lam mu : ℝ) (hmu : 0 < mu) (h : 0 ≤ lam + mu) (ε : Fin 2 → Fin 2 → ℝ) :
    0 ≤ lameStrainEnergy lam mu ε :=
  lameStrainEnergy_nonneg two_pos hmu.le (by push_cast; linarith) ε

end Coelestis.Elasticity.Test
