import Coelestis.SolidState.MonoclinicCentering

/-! SS-11 known-answer checks for the monoclinic shear and centered representatives. -/

set_option autoImplicit false
namespace Coelestis.SolidState

example :
    (fun w : OrthoParity => (w.1, w.2.1 + w.1, w.2.2)) '' {0, (1,1,1)} =
      ({0, (1,0,1)} : Set OrthoParity) :=
  monoclinic_centering_reindex.2

/-- The classification applied to the set cut out by `j = 0` and `i = k`, which is not
written as a listed case: every hypothesis holds, and the member `(1, 0, 1)` excludes the
other three alternatives, so the theorem identifies the set as `{0, (1, 0, 1)}`. -/
example : {x : OrthoParity | x.2.1 = 0 ∧ x.1 = x.2.2} = {0, (1, 0, 1)} := by
  have hMem : ((1, 0, 1) : OrthoParity) ∈ {x : OrthoParity | x.2.1 = 0 ∧ x.1 = x.2.2} := by
    decide
  rcases monoclinic_half_grid_centering {x : OrthoParity | x.2.1 = 0 ∧ x.1 = x.2.2}
      (by decide) (by decide) (by decide) (by decide) with h | h | h | h
  · rw [h] at hMem
    exact absurd hMem (by simp [orthoP])
  · exact h
  · rw [h] at hMem
    exact absurd hMem (by decide)
  · rw [h] at hMem
    exact absurd hMem (by decide)

end Coelestis.SolidState
