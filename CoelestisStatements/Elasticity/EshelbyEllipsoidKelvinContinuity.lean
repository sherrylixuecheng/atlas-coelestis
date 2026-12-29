import CoelestisStatements.Elasticity.EshelbyEllipsoidDensityMoments
import CoelestisStatements.Elasticity.EshelbyKelvinScalarKernelIntegrability
import CoelestisStatements.Elasticity.EshelbyCenteredBallDerivativeExchange

/-! # EA-14 · Continuity of translated volume kernels across the ellipsoid interface -/

set_option autoImplicit false

open LiebThirring MeasureTheory

namespace Coelestis.Elasticity

/-- A translated locally integrable kernel has continuous volume average over the ellipsoid. -/
theorem eshelby_ellipsoid_translated_volume_continuous (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (f : Position → ℝ) (hf : LocallyIntegrable (fun z : Position => f (0 - z))) :
    Continuous (fun x : Position => ∫ y in eshelbyEllipsoidRegion a, f (x - y)) := by
  sorry

/-- The actual Kelvin dipole volume displacement is continuous on all of space, including the interface. -/
theorem eshelby_ellipsoid_kelvin_volume_continuous (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    Continuous (eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E) := by
  sorry

end Coelestis.Elasticity
