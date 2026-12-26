import Coelestis.AdvancedQuantum.KochenSpeckerThree

/-! Tests for QA-12 (dimension three and the low-dimensional boundary).
Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- The new range is nonempty at the previously open dimension: `ℝ³`. -/
example (v : EuclideanSpace ℝ (Fin 3) → ℕ) : ¬ IsKSAssignment ℝ v :=
  kochen_specker_of_three_le (by simp) v

/-- The same over `ℂ³`. -/
example (v : EuclideanSpace ℂ (Fin 3) → ℕ) : ¬ IsKSAssignment ℂ v :=
  kochen_specker_of_three_le (by simp) v

/-- The dimension hypothesis cannot be weakened to two. -/
example : ¬ ∀ v : EuclideanSpace ℂ (Fin 2) → ℕ, ¬ IsKSAssignment ℂ v :=
  fun h => h ksTwo isKSAssignment_ksTwo

/-- Known values: the first axis has value one and the second has value zero. -/
example : ksTwo (EuclideanSpace.single 0 1) = 1 ∧ ksTwo (EuclideanSpace.single 1 1) = 0 := by
  constructor <;> simp [ksTwo]

end Coelestis.AdvancedQuantum
