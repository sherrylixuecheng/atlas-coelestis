import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinInteriorStrain
import CoelestisStatements.Elasticity.EshelbyCenteredBallDerivativeExchange
import CoelestisStatements.Elasticity.EshelbyBallVolumePotentials
import CoelestisStatements.Elasticity.EshelbyKelvinScalarKernelIntegrability

/-!
# EA-14 · Uniform strain of the actual Kelvin volume displacement

For constant eigenstrain and positive semiaxes in an infinite equal-modulus
isotropic medium, the Kelvin volume displacement equals its scalar-potential
form in the open ellipsoid, with constant symmetric coordinate gradient.
-/

set_option autoImplicit false

open WithLp

namespace Coelestis.Elasticity

/-- At interior field points the actual Kelvin volume displacement equals its scalar-potential form. -/
theorem eshelby_ellipsoid_kelvin_volume_eq_potentials_interior (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) (hx : eshelbyConfocalLevel a x 0 < 1) (i : Fin 3) :
    eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 x) i =
      eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E x i := by
  sorry

/-- The symmetric coordinate gradient of the actual Kelvin volume displacement is uniform inside the ellipsoid. -/
theorem eshelby_ellipsoid_kelvin_actual_uniform_strain (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ S : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) ∧
      ∀ (x : Fin 3 → ℝ), eshelbyConfocalLevel a x 0 < 1 → ∀ i j,
        (kelvinPartial (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j x +
          kelvinPartial (fun y => eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) j) i x) / 2 =
          S i j := by
  sorry

end Coelestis.Elasticity
