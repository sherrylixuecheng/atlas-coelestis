import CoelestisStatements.QuantumFieldTheory.EuclideanBubbleDispersion
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# QF-231 · The once-subtracted bubble dispersion integral on the cut plane

For positive internal masses, the normal threshold is `k = (a+b)^2`.
The cut weight from the real two-particle jump defines a once-subtracted
complex dispersion kernel. Every off-cut point has a neighborhood on
which that kernel and its complex derivative have an integrable
inverse-square spectral bound. The dispersion integral is holomorphic
there and equals the zero-subtracted invariant bubble. The equality uses
the known spacelike formula and analytic uniqueness for the connected
cut plane. Boundary values on the cut and other diagrams are separate.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Invariant plane with the closed normal-threshold ray removed. -/
def unequalBubbleDispersionDomain (a b : ℝ) : Set ℂ :=
  {z | z.re < (a + b) ^ 2 ∨ z.im ≠ 0}

/-- Once-subtracted spectral kernel with the physical unequal-mass cut weight. -/
noncomputable def unequalBubbleComplexDispersionKernel (a b : ℝ) (z : ℂ) (w : ℝ) : ℂ :=
  (unequalBubbleCutWeight a b w : ℂ) * (z / ((w : ℂ) * ((w : ℂ) - z)))

/-- Complex dispersion integral in the four-dimensional Euclidean normalization. -/
noncomputable def unequalBubbleComplexDispersion (a b : ℝ) (z : ℂ) : ℂ :=
  (Real.pi : ℂ) ^ 2 * ∫ w in Ioi ((a + b) ^ 2), unequalBubbleComplexDispersionKernel a b z w

/-- A common inverse-square majorant controls the dispersion kernel and its invariant
derivative on a closed neighborhood of any off-cut point. -/
theorem unequal_bubble_dispersion_local_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : z ∈ unequalBubbleDispersionDomain a b) :
    ∃ r > 0, ∃ C > 0, Metric.closedBall z r ⊆ unequalBubbleDispersionDomain a b ∧
      ∀ u ∈ Metric.closedBall z r, ∀ w ∈ Ioi ((a + b) ^ 2),
        ‖unequalBubbleComplexDispersionKernel a b u w‖ ≤ C / w ^ 2 ∧
        ‖(unequalBubbleCutWeight a b w : ℂ) / ((w : ℂ) - u) ^ 2‖ ≤ C / w ^ 2 := by
  sorry

/-- The spectral integral converges absolutely off the cut and can be differentiated there. -/
theorem unequal_bubble_complex_dispersion_hasDerivAt (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    {z : ℂ} (hz : z ∈ unequalBubbleDispersionDomain a b) :
    IntegrableOn (unequalBubbleComplexDispersionKernel a b z) (Ioi ((a + b) ^ 2)) ∧
      HasDerivAt (unequalBubbleComplexDispersion a b)
        ((Real.pi : ℂ) ^ 2 * ∫ w in Ioi ((a + b) ^ 2),
          (unequalBubbleCutWeight a b w : ℂ) / ((w : ℂ) - z) ^ 2) z := by
  sorry

/-- The actual complex dispersion integral equals the zero-subtracted bubble
throughout the invariant cut plane. -/
theorem euclidean_bubble_once_subtracted_dispersion_cutPlane (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    EqOn (euclideanBubbleZeroSubtracted a b) (unequalBubbleComplexDispersion a b)
      (unequalBubbleDispersionDomain a b) := by
  sorry

end Coelestis.QuantumFieldTheory
