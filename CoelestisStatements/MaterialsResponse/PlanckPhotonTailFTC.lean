import CoelestisStatements.MaterialsResponse.PlanckPhotonTailDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! MR-15 · Conditional FTC for the full Planck photon tail.

The explicit tail-to-interval representation is recorded as a hypothesis. It
is the improper-integral bridge needed before applying the interval FTC.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

theorem planckPhotonTail_hasDerivAt_of_interval_representation
    (T g C : ℝ) (hT : 0 < T) (hg : 0 < g)
    (hcont : ContinuousOn (planckPhotonSpectrum T) (Ici g))
    (hRep : ∀ x ∈ Ici g, sqPhotonTail T x =
      C - ∫ e in g..x, planckPhotonSpectrum T e) :
    HasDerivWithinAt (sqPhotonTail T) (-planckPhotonSpectrum T g) (Ici g) g := by
  sorry

end Coelestis.MaterialsResponse
