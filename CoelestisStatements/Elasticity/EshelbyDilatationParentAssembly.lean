import CoelestisStatements.Elasticity.EshelbySphericalDilatation
import Mathlib
set_option autoImplicit false
namespace Coelestis.Elasticity
theorem eshelby_dilatation_parent_assembly (K G e R : ℝ) (hK : 0 < K) (hG : 0 < G)
    (hR : 0 < R) :
    let A := eshelbyDilatationFactor K G e
    let uIn := fun r : ℝ => A * r
    let uOut := fun r : ℝ => A * R ^ 3 / r ^ 2
    let rrIn := eshelbyRadialStress K G e uIn
    let ttIn := eshelbyTangentialStress K G e uIn
    let rrOut := eshelbyRadialStress K G 0 uOut
    let ttOut := eshelbyTangentialStress K G 0 uOut
    uIn R = uOut R ∧ rrIn R = rrOut R ∧
      (∀ r, 0 < r → r < R → deriv uIn r = A ∧ uIn r / r = A ∧
        deriv rrIn r + 2 / r * (rrIn r - ttIn r) = 0) ∧
      (∀ r, R < r → deriv rrOut r + 2 / r * (rrOut r - ttOut r) = 0) := by
  exact eshelby_spherical_dilatation K G e R hK hG hR
end Coelestis.Elasticity
