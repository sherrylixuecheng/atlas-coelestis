import Coelestis.ParticlePhysics.PionPhaseJacobian

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

example : pionRadialEnergy 0 1 = 2 := by norm_num [pionRadialEnergy]

example : HasDerivAt (pionRadialEnergy 0) 2 1 := by
  simpa using (pion_radial_shell 2 0 1 (by norm_num) (by norm_num)
    (by norm_num [pionRadialEnergy])).1

end Coelestis.ParticlePhysics
