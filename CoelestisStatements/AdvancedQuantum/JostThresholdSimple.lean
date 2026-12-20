import CoelestisStatements.AdvancedQuantum.CompactSupportRegularSolution

/-!
# QA-07 · Simplicity of the threshold zero of the s-wave Jost function

For a potential continuous on the finite interval `[0, R]`, a zero of the
QA-43 Jost function at zero momentum is simple. The regular solution and
its radial derivative are even in momentum, so the derivative of the Jost
function at the threshold is `φ(0, R) i`. The radial ODE and the normalized
initial derivative forbid simultaneous vanishing of the value and slope
at the edge. This gives the local input at the origin for a Levinson contour.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Complex

namespace Coelestis.AdvancedQuantum

/-- The zero-energy Jost zero is simple, with an explicit nonzero derivative. -/
theorem jostFunction_threshold_simple (R : ℝ) (V : ℝ → ℂ) (hR : 0 ≤ R)
    (hV : ContinuousOn V (Icc 0 R)) (hZero : jostFunction R V 0 = 0) :
    HasDerivAt (jostFunction R V) (regularSolution R V 0 R * I) 0 ∧
      regularSolution R V 0 R * I ≠ 0 := by
  sorry

end Coelestis.AdvancedQuantum
