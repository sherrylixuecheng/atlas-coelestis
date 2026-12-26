import Coelestis.GeneralRelativity.SchwarzschildDeflectionBounds

/-!
# GR-03 · Tests

The two bounds are applied at `ε = 0` and `ε = 1/6`.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- Known answer: no mass, no deflection. -/
example : schwarzschildDeflection 0 = 0 := by simp [schwarzschildDeflection]

/-- The bound applied at the end of its range. -/
example : 2 / 3 ≤ schwarzschildDeflection (1 / 6) ∧ schwarzschildDeflection (1 / 6) ≤ 7 / 6 := by
  have h := schwarzschildDeflection_bounds (ε := 1 / 6) ⟨by norm_num, le_rfl⟩
  constructor <;> linarith [h.1, h.2]

end CoelestisTest.GeneralRelativity
