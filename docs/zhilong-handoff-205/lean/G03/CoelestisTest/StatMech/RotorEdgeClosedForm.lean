import Coelestis.StatMech.RotorEdgeClosedForm

/-! # Tests: SM-29 (extension draft) · Closed form of the rotor edge Taylor coefficients

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.StatMech

open Coelestis.StatMech Matrix

/-- Known answer for three components: `sinh J / J = Σ J^(2k) / (2k + 1)!`, so the coefficient of
`J²` in the trivial channel is `1/6`. -/
example : PC621Weight.edgeTaylor 3 0 1 = 1 / 6 := by
  rw [rotor_edgeTaylor_closed_form 3 0 1 (by norm_num)]
  norm_num [Finset.prod_range_succ]

/-- Known answer for two components: the coefficient of `J³` in the first Bessel function
`I₁(J) = J/2 + J³/16 + …` is `1/16`. -/
example : PC621Weight.edgeTaylor 2 1 1 = 1 / 16 := by
  rw [rotor_edgeTaylor_closed_form 2 1 1 (by norm_num)]
  norm_num [Finset.prod_range_succ]

/-- Known answer for one component (Ising): `cosh J` has `J²` coefficient `1/2`. -/
example : PC621Weight.edgeTaylor 1 0 1 = 1 / 2 := by
  rw [rotor_edgeTaylor_closed_form 1 0 1 le_rfl]
  norm_num [Finset.prod_range_succ]

end CoelestisTest.StatMech
