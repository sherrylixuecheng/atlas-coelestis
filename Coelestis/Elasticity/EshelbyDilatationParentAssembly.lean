import Coelestis.Elasticity.EshelbySphericalDilatation
set_option autoImplicit false
namespace Coelestis.Elasticity
/-- Human reference: Eshelby's spherical inclusion solution, Proc. Roy. Soc.
A 241 (1957), 376, https://doi.org/10.1098/rspa.1957.0140. -/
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
      (∀ r, R < r → deriv rrOut r + 2 / r * (rrOut r - ttOut r) = 0) :=
  eshelby_spherical_dilatation K G e R hK hG hR
end Coelestis.Elasticity
