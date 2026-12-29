import CoelestisStatements.QuantumFieldTheory.EuclideanBubbleJointBoundary
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Once-subtracted spacelike dispersion relation for the unequal-mass bubble (QF-32)

For positive internal masses, the physical cut weight is the length of the
set of Feynman parameters on which the real denominator is negative. The
weight vanishes up through the normal threshold and gives the physical
jump in the normalization inherited from the four-dimensional Euclidean
bubble.

For nonnegative t, the zero-momentum-subtracted bubble at invariant −t
is the cut-weight integral against the once-subtracted dispersion kernel.
Tonelli's integrability argument permits exchange of the spectral
parameter and the Feynman parameter. At a fixed Feynman parameter, the
spectral half-line integral is the logarithm of the shifted denominator
over the zero-momentum denominator. This establishes the spacelike
representation. Continuation of the dispersion integral to the cut and
other loop graphs are separate.

Catalogue parent: QF-32. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex MeasureTheory Filter Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The dimensionless cut weight as a function of the squared invariant. -/
noncomputable def unequalBubbleCutWeight (a b w : ℝ) : ℝ :=
  if (a + b) ^ 2 < w then
    Real.sqrt (unequalBubbleKallen w (a ^ 2) (b ^ 2)) / w
  else 0

/-- The physical cut weight is the measure of the negative-denominator
parameters, and fixes the normalization of the actual bubble jump. -/
theorem unequal_bubble_cut_weight_measure (a b w : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (volume.restrict (Icc (0 : ℝ) 1)).real {x | unequalBubbleDenominator a b w x < 0} =
      unequalBubbleCutWeight a b w ∧
    euclideanBubblePhysicalJump a b w =
      ((2 * Real.pi ^ 3 * unequalBubbleCutWeight a b w : ℝ) : ℂ) * I := by
  sorry

/-- The absolutely integrable once-subtracted physical dispersion integral
equals the actual zero-subtracted bubble on the spacelike ray. -/
theorem euclidean_bubble_spacelike_once_subtracted_dispersion (a b t : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    let F (w : ℝ) := unequalBubbleCutWeight a b w * (t / (w * (w + t)))
    IntegrableOn F (Ioi ((a + b) ^ 2)) ∧
    euclideanBubbleZeroSubtracted a b ((-t : ℝ) : ℂ) =
      -((Real.pi : ℂ) ^ 2 * ((∫ w in Ioi ((a + b) ^ 2), F w : ℝ) : ℂ)) := by
  sorry

end Coelestis.QuantumFieldTheory
