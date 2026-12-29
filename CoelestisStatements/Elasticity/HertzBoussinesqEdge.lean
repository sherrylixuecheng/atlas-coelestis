import CoelestisStatements.Elasticity.HertzBoussinesqPolarReduction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# EA-42 · Boussinesq potential at the Hertz disk edge

For the prescribed semi-ellipsoidal pressure on a disk of radius a > 0, evaluate
the Boussinesq integral at (a,0). The polar Jacobian cancels the singular denominator
away from the polar origin. The resulting integrand is continuous and bounded by a
on the fixed radial box [0,2a] × [-π,π]. Dominated convergence identifies the edge
value with the limit of the interior formula from EA-67. This concerns the potential
at the rim, without imposing any exterior gap condition. Writer GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion
  Filter Topology

namespace Coelestis.Elasticity

/-- The Boussinesq integral of the prescribed Hertz pressure at the disk rim. -/
theorem hertz_boussinesq_integral_edge (p₀ a : ℝ) (ha : 0 < a) :
    ∫ q in disk a, hertzPressure p₀ a q / √((q.1 - a) ^ 2 + q.2 ^ 2) =
      π ^ 2 * p₀ * a / 4 := by
  sorry

end Coelestis.Elasticity
