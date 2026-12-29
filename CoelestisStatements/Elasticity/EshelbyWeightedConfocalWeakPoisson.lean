import CoelestisStatements.Elasticity.EshelbyWeightedConfocalTail
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# EA-14 · Weak Poisson equation for the weighted confocal potential

For positive semiaxes and a positive integer density power, the weak
Laplacian of the normalized weighted confocal potential is the negative
clipped power of the ellipsoidal deficit. Tests are compactly supported
and twice continuously differentiable. Bollimpalli (2022), §2, Eq. (6),
DOI 10.1093/mnras/stac2153, gives the weighted confocal expression.
-/

set_option autoImplicit false

open Laplacian MeasureTheory WithLp

namespace Coelestis.Elasticity

/-- The weighted confocal potential has Euclidean weak Laplacian minus its clipped density. -/
theorem eshelby_weighted_confocal_weak_poisson (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hm : 0 < m)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, eshelbyWeightedConfocalPotential a (ofLp x) m * Δ φ x) =
      -(∫ x, max 0 (eshelbyConfocalDeficit a (ofLp x) 0) ^ m * φ x) := by
  sorry

end Coelestis.Elasticity
