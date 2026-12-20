import Coelestis.Elasticity.EshelbyEllipsoidParentFiniteModel

set_option autoImplicit false
namespace Coelestis.Elasticity
example : (0 : Fin 3 → ℝ) ∈ axisAlignedEllipsoid 1 1 1 := by
  simp [axisAlignedEllipsoid, ellipsoidQuadratic]
end Coelestis.Elasticity
