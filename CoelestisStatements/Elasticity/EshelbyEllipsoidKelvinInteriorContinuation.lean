import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinActualInterior
import CoelestisStatements.Elasticity.EshelbyKelvinExteriorVolume

/-! # EA-14 · Smooth continuation of the actual interior Kelvin displacement -/

set_option autoImplicit false

open WithLp
open scoped ContDiff

namespace Coelestis.Elasticity

/-- The actual interior Kelvin displacement has a global smooth continuation. -/
theorem eshelby_ellipsoid_kelvin_interior_continuation (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ g : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiff ℝ ∞ g ∧
      ∀ y : Fin 3 → ℝ, eshelbyConfocalLevel a y 0 < 1 →
        g y = eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) := by
  sorry

end Coelestis.Elasticity
