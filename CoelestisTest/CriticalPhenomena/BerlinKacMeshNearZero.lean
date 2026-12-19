import Coelestis.CriticalPhenomena.BerlinKacMeshNearZero

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

example : berlinKacWedgeSum 1 1 (fun _ _ _ => 1) = 1 := by
  norm_num [berlinKacWedgeSum, show Finset.Icc 1 1 = {1} by simp]

example : berlinKacWedgeSum 0 1 (fun _ _ _ => 0) = 0 := by
  simp [berlinKacWedgeSum]

end Coelestis.CriticalPhenomena
