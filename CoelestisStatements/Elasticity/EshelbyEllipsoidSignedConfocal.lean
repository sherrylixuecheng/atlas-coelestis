import CoelestisStatements.Elasticity.EshelbyEllipsoidExteriorCoordinate
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # EA-14 · Smooth continuation of the exterior confocal coordinate at the interface -/

set_option autoImplicit false

open Filter
open scoped ContDiff Topology

namespace Coelestis.Elasticity

/-- The actual exterior cutoff has a smooth signed continuation at every ellipsoid interface point. -/
theorem eshelby_ellipsoid_confocal_signed_extension (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (hx : eshelbyConfocalLevel a x 0 = 1) :
    ∃ ψ : (Fin 3 → ℝ) → ℝ, ContDiffAt ℝ ∞ ψ x ∧ ψ x = 0 ∧
      (∀ᶠ y in 𝓝 x, eshelbyConfocalLevel a y (ψ y) = 1) ∧
      (∀ᶠ y in 𝓝 x, 1 < eshelbyConfocalLevel a y 0 → ψ y = eshelbyExteriorConfocalParameter a y) := by
  sorry

end Coelestis.Elasticity
