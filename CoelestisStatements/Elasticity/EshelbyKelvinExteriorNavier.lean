import CoelestisStatements.Elasticity.EshelbyKelvinExteriorVolume

/-! # EA-14 · Exterior Navier equilibrium of the Kelvin volume displacement -/

set_option autoImplicit false

open LiebThirring WithLp

namespace Coelestis.Elasticity

/-- In the open exterior, the actual Kelvin volume displacement satisfies the Lamé Navier equation. -/
theorem eshelby_ellipsoid_kelvin_volume_navier_exterior (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (hx : 1 < eshelbyConfocalLevel a x 0)
    (i : Fin 3) :
    μ * (∑ j, kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j) j x) +
    (lam + μ) * (∑ j, kelvinPartial (kelvinPartial
      (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) j) j) i x) = 0 := by
  sorry

end Coelestis.Elasticity
