import Coelestis.SolidState.OrthorhombicCentering

/-! SS-11 · Conventional face and body centers. -/
namespace Coelestis.SolidState

example : orthoCycle (0,1,1) = (1,1,0) := rfl
example : orthoCycle (orthoCycle (1,0,1)) = (1,1,0) := rfl
example : orthoSite (1,1,1) = (1/2,1/2,1/2) := rfl
example : (1,1,0) ∈ orthoF ∧ (1,1,1) ∉ orthoF := by
  simp [orthoF, show (0 : OrthoParity) = (0,0,0) from rfl]

example : ∀ u ∈ orthoP, ∀ v ∈ orthoP, u + v ∈ orthoP := by simp [orthoP]

end Coelestis.SolidState
