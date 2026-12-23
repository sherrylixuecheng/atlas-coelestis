import Coelestis.ClassicalMechanics.BargmannBoostTranslation

/-! Tests for CM-45 (`BargmannBoostTranslation`): known answers for the
twisted product and inverse, and the commutator theorem applied to a unit
boost and a translation by 3 at mass 2, where the central charge is `6`. -/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

example : bargmannBoostTranslation 2 (1, 0, 0) (0, 3, 0) = (1, 3, 6) := by
  norm_num [bargmannBoostTranslation]

example : bargmannBoostTranslation 2 (0, 3, 0) (1, 0, 0) = (1, 3, 0) := by
  norm_num [bargmannBoostTranslation]

example : bargmannBoostTranslationInv 2 (1, 3, 0) = (-1, -3, 6) := by
  norm_num [bargmannBoostTranslationInv]

/-- Witness: the commutator of boost `(1,0,0)` and translation `(0,3,0)` at
`m = 2` is the central element `(0, 0, 2 · 3) = (0, 0, 6)`. -/
example :
    bargmannBoostTranslation 2
      (bargmannBoostTranslation 2 (bargmannBoostTranslation 2 (1, 0, 0) (0, 3, 0))
        (bargmannBoostTranslationInv 2 (1, 0, 0)))
      (bargmannBoostTranslationInv 2 (0, 3, 0)) = (0, 0, 6) := by
  have h := bargmann_boost_translation_commutator 2 (1, 0, 0) (0, 3, 0)
  simp only [] at h
  rw [h]
  norm_num

/-- The inverse law holds at a concrete element. -/
example : bargmannBoostTranslation 2 (1, 3, 0) (bargmannBoostTranslationInv 2 (1, 3, 0)) =
    (0, 0, 0) :=
  (bargmann_boost_translation_laws 2 (1, 3, 0) (0, 0, 0) (0, 0, 0)).2.2.2.1

end Coelestis.ClassicalMechanics
