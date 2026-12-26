import Coelestis.Electromagnetism.D4hSiteClassification

/-!
Tests for `Coelestis.Electromagnetism.D4hSiteClassification` (catalogue id EL-42).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism.Test

open Coelestis.Electromagnetism

/-- Non-vacuity: a Crown-13 out-of-plane site exists. -/
example : IsD4hCritical (-4 / 25) (-1 / 5) (Real.sqrt (1 / 14)) (Real.sqrt (1 / 14))
    (Real.sqrt (13 / 224)) :=
  (crown13_critical_iff _ _ _).mpr (Or.inr (Or.inr
    ⟨Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)⟩))

/-- No Cross-5 site lies off the plane `z = 0`. -/
example (x y : ℝ) : ¬ IsD4hCritical (-1 / 16) (-2 / 5) x y 1 := by
  rw [cross5_critical_iff]
  rintro (⟨-, -, h⟩ | ⟨-, -, h⟩) <;> norm_num at h

end Coelestis.Electromagnetism.Test
