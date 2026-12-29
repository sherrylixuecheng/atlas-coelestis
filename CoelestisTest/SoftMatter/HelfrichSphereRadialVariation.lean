import Coelestis.SoftMatter.HelfrichSphereRadialVariation

set_option autoImplicit false

namespace Coelestis.SoftMatter

-- At the unit sphere the nonzero bending, tension, and pressure derivatives cancel.
example : HasDerivAt (helfrichSphereRadialEnergy 2 3 1 2 (-2)) 0 1 := by
  convert helfrich_sphere_radial_hasDerivAt 2 3 1 2 (-2) (r := 1) (by norm_num) using 1 <;>
    norm_num

-- Unit sphere with only the Gaussian modulus contributing to the energy.
example : helfrichSphereRadialEnergy 0 3 0 0 0 1 = 12 * Real.pi := by
  rw [helfrich_sphere_radial_energy_eq 0 3 0 0 0 (r := 1) (by norm_num)]
  ring

end Coelestis.SoftMatter
