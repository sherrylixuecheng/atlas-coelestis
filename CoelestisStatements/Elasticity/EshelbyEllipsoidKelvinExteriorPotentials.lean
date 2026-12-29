import CoelestisStatements.Elasticity.EshelbyKelvinExteriorVolume
import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinInteriorStrain

/-! # EA-14 · Scalar-potential representation of the actual exterior Kelvin displacement -/

set_option autoImplicit false

open WithLp

namespace Coelestis.Elasticity

/-- At exterior field points the actual Kelvin volume displacement equals the scalar-potential representation. -/
theorem eshelby_ellipsoid_kelvin_volume_eq_potentials_exterior (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ)
    (hx : 1 < eshelbyConfocalLevel a x 0) (i : Fin 3) :
    eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x) i =
      eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E x i := by
  sorry

end Coelestis.Elasticity
