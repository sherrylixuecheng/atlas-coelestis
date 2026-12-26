import Coelestis.Foundations.DefiniteProportionsScope

/-! FD-03 tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.Foundations

/-- Known answer: equal atomic masses and no vacancies give mass fraction `1/2`. -/
example : metalMassFraction 16 16 0 = 1 / 2 := by
  norm_num [metalMassFraction]

/-- Non-vacuity at the endpoints `x = 0.04` and `x = 0.12` with rounded masses. -/
example : metalMassFraction 56 16 (1 / 25) ≠ metalMassFraction 56 16 (3 / 25) :=
  definite_proportions_fail_on_composition_range (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end Coelestis.Foundations
