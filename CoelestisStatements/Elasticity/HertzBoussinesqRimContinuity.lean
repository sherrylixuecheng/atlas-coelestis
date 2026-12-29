import CoelestisStatements.Elasticity.HertzBoussinesqEdge

/-!
# EA-42 · Radial Boussinesq potential through the Hertz rim

For positive radius `a` and peak pressure `p₀`, use the prescribed semi-ellipsoidal Hertz pressure
on the disk and evaluate its Boussinesq potential along the ray `(r, 0)`. Outside the disk each
source point is no closer as `r` increases. The integrand at the rim dominates the exterior
integrands and is integrable by the positive rim value from EA-68. Dominated convergence from
the exterior, together with the interior polynomial from EA-67, gives continuity at `r = a`.

This result treats the prescribed potential. The exterior nonpenetration inequality and the
selection or uniqueness of the contact pressure are outside its scope.
Source model: Hertz (1882), DOI `10.1515/crll.1882.92.156`.
Catalogue id: EA-42. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion Filter Topology

namespace Coelestis.Elasticity

/-- Boussinesq potential of the Hertz pressure at the point `(r, 0)`. -/
noncomputable def hertzRadialPotential (p₀ a r : ℝ) : ℝ :=
  ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2)

/-- The radial potential is nonincreasing on the exterior ray, including the rim. -/
theorem hertz_radialPotential_antitone_exterior {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a) :
    AntitoneOn (hertzRadialPotential p₀ a) (Ici a) := by
  sorry

/-- The radial potential has the same limit at the rim from either side. -/
theorem hertz_radialPotential_continuousAt_rim {p₀ a : ℝ} (hp : 0 < p₀) (ha : 0 < a) :
    ContinuousAt (hertzRadialPotential p₀ a) a := by
  sorry

end Coelestis.Elasticity
