import Coelestis.AMOPhysics.GrossPitaevskiiParentAssembly
set_option autoImplicit false
namespace Coelestis.AMOPhysics
#check gp_parent_local_mix
#check gp_parent_density_rigidity
#check gp_parent_stationary_comparison
example : gpDensityMix (fun _ => (1 : ℝ)) (fun _ => 1) 0 = 1 := by norm_num [gpDensityMix]
end Coelestis.AMOPhysics
