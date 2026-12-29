import CoelestisStatements.Elasticity.EshelbyEllipsoidSignedConfocal
import CoelestisStatements.Elasticity.EshelbyWeightedConfocalTail
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! # EA-14 · Exterior weighted confocal potentials at the interface -/

set_option autoImplicit false

open Filter
open scoped ContDiff Topology

namespace Coelestis.Elasticity

/-- The actual exterior weighted confocal potential has a smooth local continuation at the interface. -/
theorem eshelby_weighted_confocal_exterior_extension (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hx : eshelbyConfocalLevel a x 0 = 1) :
    ∃ g : (Fin 3 → ℝ) → ℝ, ContDiffAt ℝ ∞ g x ∧
      (∀ᶠ y in 𝓝 x, 1 < eshelbyConfocalLevel a y 0 → g y = eshelbyWeightedConfocalPotential a y m) := by
  sorry

end Coelestis.Elasticity
