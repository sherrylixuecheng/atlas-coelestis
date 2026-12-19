import Coelestis.Elasticity.EshelbySphericalDilatation

/-!
# EA-14 tests

For unit bulk modulus, shear modulus, eigenstrain and radius, the constructed
solution has interior strain 3/7 along both directions and matching traction
at the interface.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity.Test

example : eshelbyDilatationFactor 1 1 1 = 3 / 7 := by
  norm_num [eshelbyDilatationFactor]

example :
    deriv (fun r : ℝ => eshelbyDilatationFactor 1 1 1 * r) (1 / 2) = 3 / 7 ∧
      (eshelbyDilatationFactor 1 1 1 * (1 / 2)) / (1 / 2) = 3 / 7 := by
  have h := eshelby_spherical_dilatation 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hr, ht, _⟩ := h.2.2.1 (1 / 2) (by norm_num) (by norm_num)
  norm_num [eshelbyDilatationFactor] at hr ht ⊢

end Coelestis.Elasticity.Test
