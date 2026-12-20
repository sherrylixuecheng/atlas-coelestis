import Coelestis.MaterialsResponse.PlanckPhotonTailFTC
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! MR-15 improper Planck-tail decomposition at a positive gap. -/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

theorem planckPhotonTail_interval_representation (T g : ℝ)
    (hT : 0 < T) (hg : 0 < g) :
    ∀ x ∈ Ici g, sqPhotonTail T x = sqPhotonTail T g -
      ∫ e in g..x, planckPhotonSpectrum T e := by
  intro x hx
  have hInt := planck_photonSpectrum_integrableOn T g hT hg
  have hgx : g ≤ x := le_of_lt_or_eq hx
  have hSub := intervalIntegral.integral_Ioi_sub_Ioi hInt hgx
  dsimp [sqPhotonTail] at hSub ⊢
  linarith

theorem planckPhotonTail_hasDerivAt (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    HasDerivWithinAt (sqPhotonTail T) (-planckPhotonSpectrum T g) (Ici g) g :=
  planckPhotonTail_hasDerivAt_of_interval_representation T g (sqPhotonTail T g)
    hT hg (continuousOn_planckPhotonSpectrum T g hT hg)
    (planckPhotonTail_interval_representation T g hT hg)

/-- The Planck spectrum is continuous on every positive-gap tail, so the
fundamental-theorem derivative applies without a separate continuity input. -/
theorem planckPhotonTail_hasDerivAt_auto (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    HasDerivWithinAt (sqPhotonTail T) (-planckPhotonSpectrum T g) (Ici g) g := by
  exact planckPhotonTail_hasDerivAt T g hT hg

end Coelestis.MaterialsResponse
