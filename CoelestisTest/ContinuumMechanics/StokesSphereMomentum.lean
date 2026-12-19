import Coelestis.ContinuumMechanics.StokesSphereMomentum

set_option autoImplicit false

namespace CoelestisTest.ContinuumMechanics

open Coelestis.ContinuumMechanics

example : stokesSpherePressure 1 1 1 1 = -(3 / 2) := by
  simpa using (stokes_sphere_wall_momentum 1 1 1 (by norm_num)).2.2

example : stokesSphereA 1 1 2 = 19 / 32 := by
  norm_num [stokesSphereA]

end CoelestisTest.ContinuumMechanics
