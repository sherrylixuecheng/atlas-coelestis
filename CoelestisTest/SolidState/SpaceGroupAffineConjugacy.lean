import Coelestis.SolidState.SpaceGroupAffineConjugacy

/-! # SS-03 · Constant lattice cocycles and equivalent lifts -/

set_option autoImplicit false

namespace Coelestis.SolidState

example : ∃ u : PUnit → ℚ, ∀ g h,
    affineLiftDefect (fun _ => LinearMap.id) u g h = 1 := by
  let c : PUnit → PUnit → (⊤ : AddSubgroup ℚ) := fun _ _ => ⟨1, by simp⟩
  simpa [c] using space_group_realize_lattice_cocycle (G := PUnit)
    (fun _ => LinearMap.id) ⊤ c (by intro g h k; rfl)

example : affineLiftDefect (G := PUnit) (fun _ => LinearMap.id)
    (fun _ => (2 : ℚ)) PUnit.unit PUnit.unit = 2 := by
  norm_num [affineLiftDefect]

end Coelestis.SolidState
