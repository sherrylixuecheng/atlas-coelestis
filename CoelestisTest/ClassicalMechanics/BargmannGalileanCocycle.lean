import Coelestis.ClassicalMechanics.BargmannGalileanCocycle

/-!
Tests for `Coelestis.ClassicalMechanics.BargmannGalileanCocycle` (catalogue id CM-21).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics

/-- In three dimensions the unit-mass cocycle is not a coboundary. -/
example : ¬ ∃ β : GalileanGroup 3 → ℝ, ∀ g h,
    bargmannCochain 1 g h = β g + β h - β (g * h) := fun h =>
  one_ne_zero ((bargmannCochain_coboundary_iff (by norm_num) 1).mp h)

/-- The cochain is normalized at the identity. -/
example (m : ℝ) (g : GalileanGroup 3) : bargmannCochain m 1 g = 0 := by
  simp [bargmannCochain]

end Coelestis.ClassicalMechanics.Test
