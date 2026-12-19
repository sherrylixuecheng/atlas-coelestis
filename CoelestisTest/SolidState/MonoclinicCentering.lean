import Coelestis.SolidState.MonoclinicCentering

/-! SS-11 known-answer checks for the monoclinic shear and centered representatives. -/

set_option autoImplicit false
namespace Coelestis.SolidState

example : ((1,1,1) : OrthoParity) + (1,1,1) = 0 := by decide

example : (1,1,1) ∈ ({0, (1,1,1)} : Set OrthoParity) := by simp

example :
    (fun w : OrthoParity => (w.1, w.2.1 + w.1, w.2.2)) '' {0, (1,1,1)} =
      ({0, (1,0,1)} : Set OrthoParity) :=
  monoclinic_centering_reindex.2

end Coelestis.SolidState
