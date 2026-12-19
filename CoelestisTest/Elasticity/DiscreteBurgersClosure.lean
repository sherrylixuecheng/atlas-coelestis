import Coelestis.Elasticity.DiscreteBurgersClosure

/-!
# EA-08 tests

A chain along one reference edge has nonzero closure. A finite face deformation
with zero closure preserves that value. The tetrahedral balance also holds
with individual nonzero face closures.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.Test

private def unitStep (_ : Bool) : (⊤ : AddSubgroup ℤ) := ⟨1, by simp⟩

example :
    (burgersClosure ⊤ unitStep (Finsupp.single false 3) : ℤ) = 3 := by
  simp [burgersClosure, unitStep]

example :
    burgersClosure ⊤ unitStep (Finsupp.single true 3) =
      burgersClosure ⊤ unitStep (Finsupp.single false 3) := by
  apply burgersClosure_face_deformation (faces := {()})
    (boundary := fun _ => Finsupp.single true 3 - Finsupp.single false 3)
  · simp
  · simp [burgersClosure, unitStep]

private def directedStep (a b : ℤ) : ℤ :=
  if a < b then 1 else if b < a then -1 else 0

example : burgersTriangle directedStep 1 2 3 = 1 := by
  norm_num [burgersTriangle, directedStep]

example :
    burgersTriangle directedStep 1 2 3 + burgersTriangle directedStep 0 3 2 +
      burgersTriangle directedStep 0 1 3 + burgersTriangle directedStep 0 2 1 = 0 := by
  apply burgersTriangle_frank_balance
  intro a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [directedStep, h, h.not_gt]
  · simp [directedStep]
  · simp [directedStep, h, h.not_gt]

end Coelestis.Elasticity.Test
