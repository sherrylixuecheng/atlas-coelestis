import Coelestis.AMOPhysics.GrossPitaevskiiDensityMix

set_option autoImplicit false
namespace Coelestis.AMOPhysics

example : gpDensityMix (fun _ => 1) (fun _ => 1) 0 = 1 := by norm_num [gpDensityMix]

example : gpDensityMix (fun _ => 0) (fun _ => 0) 1 = 0 := by simp [gpDensityMix]

end Coelestis.AMOPhysics
