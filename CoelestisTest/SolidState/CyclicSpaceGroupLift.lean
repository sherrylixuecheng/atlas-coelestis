import Coelestis.SolidState.CyclicSpaceGroupLift

set_option autoImplicit false

open Coelestis.SolidState

-- An integer shift can be cancelled in the full lattice for the identity linear part.
example :
    ∃ l : (⊤ : AddSubgroup ℤ), ∀ x : ℤ,
      (fun y : ℤ => (AddMonoidHom.id ℤ) y + ((l : ℤ) + 3))^[2] x = x := by
  refine ⟨⟨-3, by simp⟩, ?_⟩
  intro x
  simp [Function.iterate_succ_apply]

example : cyclicLiftNorm (AddMonoidHom.id ℤ) 2 3 = 6 := by
  norm_num [cyclicLiftNorm, Finset.sum_range_succ, Function.iterate_succ_apply]
