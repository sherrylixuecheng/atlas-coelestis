import CoelestisStatements.Elasticity.EshelbyEllipsoidExteriorCoordinate
import LiebThirring.Electrostatics.Basic

/-!
# EA-14 · Continuity of the ellipsoid's Coulomb volume potential

The closed Euclidean ellipsoid with positive semiaxes is compact. The
Coulomb kernel integrated over its volume restriction near any point is
bounded by the full-space ball integral, whose radial integral is quadratic
in the radius. The part outside the unit ball is bounded by the total mass.
These estimates give continuity and a uniform finite bound for the potential.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MeasureTheory Metric Set WithLp
open scoped ENNReal

namespace Coelestis.Elasticity

/-- The closed ellipsoid in Euclidean coordinates. -/
def eshelbyEllipsoidRegion (a : Fin 3 → ℝ) : Set Position :=
  {x | eshelbyConfocalLevel a (ofLp x) 0 ≤ 1}

/-- Positive semiaxes give a compact ellipsoid. -/
theorem isCompact_eshelby_ellipsoid_region (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    IsCompact (eshelbyEllipsoidRegion a) := by
  sorry

/-- The local Coulomb integral of the ellipsoid's volume is bounded by the radial ball integral. -/
theorem eshelby_ellipsoid_coulomb_near_field (a : Fin 3 → ℝ)
    (x : Position) (r : ℝ) (hr : 0 < r) :
    (∫⁻ y in ball x r, coulombKernel x y ∂volume.restrict (eshelbyEllipsoidRegion a)) ≤
      ENNReal.ofReal (3 * (volume : Measure Position).real (ball 0 1) * r ^ 2 / 2) := by
  sorry

/-- The ellipsoid volume potential is continuous and has a uniform finite upper bound. -/
theorem eshelby_ellipsoid_coulomb_volume_regular (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    let β := volume.restrict (eshelbyEllipsoidRegion a)
    Continuous (fun x => (coulombPotential β x).toReal) ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ x, coulombPotential β x ≤ C := by
  sorry

end Coelestis.Elasticity
