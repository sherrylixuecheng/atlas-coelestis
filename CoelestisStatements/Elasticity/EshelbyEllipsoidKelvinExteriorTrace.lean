import CoelestisStatements.Elasticity.EshelbyEllipsoidBiPotentialExteriorExtension
import CoelestisStatements.Elasticity.EshelbyEllipsoidKelvinExteriorPotentials

/-! # EA-14 · A smooth local exterior continuation of the Kelvin displacement -/

set_option autoImplicit false

open Filter WithLp
open scoped ContDiff Topology

namespace Coelestis.Elasticity

/-- The actual exterior displacement has a smooth continuation at an interface point. -/
theorem eshelby_ellipsoid_kelvin_exterior_continuation (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ g : (Fin 3 → ℝ) → (Fin 3 → ℝ), ContDiffAt ℝ ∞ g x ∧
      (∀ᶠ y in 𝓝 x, 1 < eshelbyConfocalLevel a y 0 →
        g y = eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y)) := by
  sorry

/-- The exterior Cartesian displacement gradient has a finite one-sided trace at each interface point. -/
theorem eshelby_ellipsoid_kelvin_exterior_gradient_trace (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1)
    (lam μ ν : ℝ) (hμ : 0 < μ) (hν : ν < 1 / 2) (hLam : (1 - 2 * ν) * lam = 2 * μ * ν)
    (hLong : lam + 2 * μ ≠ 0) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ A : Fin 3 → Fin 3 → ℝ, ∀ i j,
      Tendsto (kelvinPartial (fun y =>
        eshelbyEllipsoidKelvinVolumeDisplacement a lam μ ν E (toLp 2 y) i) j)
        (𝓝[{y | 1 < eshelbyConfocalLevel a y 0}] x) (𝓝 (A i j)) := by
  sorry

end Coelestis.Elasticity
