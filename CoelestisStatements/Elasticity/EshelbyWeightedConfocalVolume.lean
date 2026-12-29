import CoelestisStatements.Elasticity.EshelbyWeightedConfocalWeakPoisson
import LiebThirring.Analysis.FundamentalSolution

/-!
# EA-14 · Newtonian volume representation of weighted confocal potentials

For positive semiaxes and a positive integer density power, the normalized
weighted confocal expression equals the volume integral of the clipped
ellipsoidal density against the Newtonian kernel. The field point is any
point of Euclidean three-space. See Bollimpalli (2022), §2, Eq. (6),
DOI 10.1093/mnras/stac2153.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory WithLp

namespace Coelestis.Elasticity

/-- The weighted confocal expression gives the actual inverse-distance potential of its density. -/
theorem eshelby_weighted_confocal_eq_newtonian_volume (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (hm : 0 < m) (x : Position) :
    eshelbyWeightedConfocalPotential a (ofLp x) m =
      (4 * Real.pi)⁻¹ * ∫ y, max 0 (eshelbyConfocalDeficit a (ofLp y) 0) ^ m * ‖x - y‖⁻¹ := by
  sorry

end Coelestis.Elasticity
