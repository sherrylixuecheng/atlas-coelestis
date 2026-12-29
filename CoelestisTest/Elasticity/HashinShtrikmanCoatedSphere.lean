import Coelestis.Elasticity.HashinShtrikmanCoatedSphere

/-!
# EA-16 · A physical coated-sphere fixture

The core radius is 1, the outer radius is 2 and the imposed outer dilation
is 1. A bulk-modulus-2 core and a bulk- and shear-modulus-1 coat give bulk
response 12/11 and actual outer radial traction 36/11.
-/

namespace Coelestis.Elasticity.HashinShtrikmanCoatedSphereTest

example :
    IsCoatedSphereRadialSolution 1 2 2 1 1 1 1
      (coatedSphereCore 1 2 2 1 1 1) (coatedSphereCoat 1 2 2 1 1 1) ∧
      eshelbyRadialStress 1 1 0 (coatedSphereCoat 1 2 2 1 1 1) 2 = 36 / 11 := by
  obtain ⟨hSolution, hPressure⟩ :=
    coated_sphere_hydrostatic_response 1 2 2 1 1 1 1 one_pos
      (by norm_num) (by norm_num) one_pos one_pos one_pos
  refine ⟨hSolution, ?_⟩
  rw [hPressure]
  norm_num [hsBulkLower, coatedSphereCoreFraction]

end Coelestis.Elasticity.HashinShtrikmanCoatedSphereTest
