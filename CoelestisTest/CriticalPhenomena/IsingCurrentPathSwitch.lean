import Coelestis.CriticalPhenomena.IsingCurrentPathSwitch

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open Set
open scoped symmDiff

example : isingCurrentParity (fun _ : Unit => (Set.univ : Set Unit)) ({()} : Set Unit) () = 1 := by
  simp [isingCurrentParity]

example : (∅ : Set Unit) ∆ ({()} : Set Unit) = ({()} : Set Unit) := by simp

end Coelestis.CriticalPhenomena
