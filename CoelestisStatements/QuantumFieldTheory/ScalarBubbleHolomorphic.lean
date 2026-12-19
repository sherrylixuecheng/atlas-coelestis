import CoelestisStatements.QuantumFieldTheory.ScalarBubbleParameterReduction
import Mathlib

/-!
# QF-32 · Holomorphic continuation of the subtracted scalar bubble

The equal-mass Feynman-parameter bubble has a holomorphic extension to
the complex invariant-energy plane slit from the two-particle threshold.
On the spacelike real axis it agrees with the subtracted Euclidean radial
integral. A compact parameter interval gives a neighborhood-uniform bound
for differentiation under the integral. The original four-dimensional
loop reduction and invariant-edge boundary limit are separate steps.
-/

set_option autoImplicit false

open Set MeasureTheory Filter Complex
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The invariant energy avoids the normal-threshold ray. -/
def scalarBubbleSlit (m : ℝ) : Set ℂ := {z | z.re < 4 * m ^ 2 ∨ z.im ≠ 0}

/-- The affine complex Feynman denominator. -/
def scalarBubbleComplexDenominator (m : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((m ^ 2 : ℝ) : ℂ) - z * ((x * (1 - x) : ℝ) : ℂ)

/-- Subtraction at zero fixes the additive constant of the analytic bubble. -/
noncomputable def scalarBubbleAnalytic (m : ℝ) (z : ℂ) : ℂ :=
  ∫ x in Icc (0 : ℝ) 1,
    Complex.log ((m ^ 2 : ℝ) : ℂ) - Complex.log (scalarBubbleComplexDenominator m z x)

private theorem scalar_bubble_denominator_slit {m : ℝ} (hm : 0 < m) {z : ℂ}
    (hz : z ∈ scalarBubbleSlit m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    scalarBubbleComplexDenominator m z x ∈ Complex.slitPlane := by
  sorry

set_option maxHeartbeats 800000 in
/-- The parameter log defines a complex differentiable amplitude off the cut. -/
theorem scalar_bubble_holomorphic (m : ℝ) (hm : 0 < m) :
    DifferentiableOn ℂ (scalarBubbleAnalytic m) (scalarBubbleSlit m) := by
  sorry

/-- The extension agrees with the actual subtracted radial integral
throughout the spacelike region. -/
theorem scalar_bubble_holomorphic_spacelike (m s : ℝ) (hm : 0 < m) (hs : s ≤ 0) :
    scalarBubbleAnalytic m (s : ℂ) =
      ((∫ x in Icc (0 : ℝ) 1, ∫ u in Ioi (0 : ℝ),
        (u / (u + scalarBubbleDenominator m s x) ^ 2 - u / (u + m ^ 2) ^ 2)) : ℂ) := by
  sorry

end Coelestis.QuantumFieldTheory
