import Coelestis.GeneralRelativity.SphericalYangMillsEnergyBounds

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

example : CFT.EYM.pr 1 0 0 1 = -1 / 2 := by norm_num [CFT.EYM.pr]

example : |CFT.EYM.pr 1 0 0 1| ≤ CFT.EYM.rho 1 0 0 1 :=
  (spherical_yang_mills_principal_pressure_bounds 1 0 0 1 one_ne_zero one_ne_zero).2.1


/-- Known answers at `g = 1`, `W = 3`, `W₁ = 2`, `r = 2`: magnetic term `(1 − 9)/4 = −2`,
electric-type term `W₁/r = 1`, so `ρ = 3`, `p_r = −1`, `p_T = 2` (trace `−ρ + p_r + 2p_T = 0`). -/
example : CFT.EYM.rho 1 3 2 2 = 3 ∧ CFT.EYM.pr 1 3 2 2 = -1 ∧ CFT.EYM.pT 1 3 2 2 = 2 := by
  norm_num [CFT.EYM.rho, CFT.EYM.pr, CFT.EYM.pT]

/-- The bounds at the same non-trivial point: `|p_r| = 1 ≤ 3`, `|p_T| = 2 ≤ 3`, and since
`W₁ ≠ 0` the radial pressure is not `−ρ`. -/
example : |CFT.EYM.pr 1 3 2 2| ≤ CFT.EYM.rho 1 3 2 2 ∧ |CFT.EYM.pT 1 3 2 2| ≤ CFT.EYM.rho 1 3 2 2 ∧
    CFT.EYM.pr 1 3 2 2 ≠ -CFT.EYM.rho 1 3 2 2 := by
  have h := spherical_yang_mills_principal_pressure_bounds 1 3 2 2 one_ne_zero two_ne_zero
  refine ⟨h.2.1, h.2.2.1, fun hEq => ?_⟩
  have := h.2.2.2.1 hEq
  norm_num at this

end Coelestis.GeneralRelativity
