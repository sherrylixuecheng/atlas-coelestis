import Coelestis.Spectroscopy.KashaCriterion

/-! Tests for SP-10: non-vacuity witnesses and known values.
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.Spectroscopy

/-- Known value: ten photons in eleven come from the higher state. -/
example : higherStatePhotonFraction 1 100 (1 / 1000) = 10 / 11 := by
  norm_num [higherStatePhotonFraction]

/-- With a fully emissive lowest state the same rates satisfy the bound for `ε = 1/100`. -/
example : higherStatePhotonFraction 1 100 1 ≤ (1 / 100) / (1 + 1 / 100) :=
  (higherStatePhotonFraction_le_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num)

end Coelestis.Spectroscopy
