import Coelestis.MaterialsResponse.PlanckPhotonTailFTC
import Coelestis.MaterialsResponse.PlanckPhotonTailIntervalRepresentation

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

example (T g C : ℝ) (hT : 0 < T) (hg : 0 < g)
    (hcont : ContinuousOn (planckPhotonSpectrum T) (Ici g))
    (hRep : ∀ x ∈ Ici g, sqPhotonTail T x =
      C - ∫ e in g..x, planckPhotonSpectrum T e) :
    HasDerivWithinAt (sqPhotonTail T) (-planckPhotonSpectrum T g) (Ici g) g :=
  planckPhotonTail_hasDerivAt_of_interval_representation T g C hT hg hcont hRep


/-- Concrete instance at `T = 3`, `g = 3 log 2`, with `C = N(g)`: the continuity and interval
representation hypotheses are discharged by the project's own lemmas. Known answer: the
derivative there is `−(3 log 2)² /(2 − 1) = −9 (log 2)²`. -/
example : HasDerivWithinAt (sqPhotonTail 3) (-(9 * Real.log 2 ^ 2)) (Ici (3 * Real.log 2))
    (3 * Real.log 2) := by
  have hg : 0 < 3 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hval : planckPhotonSpectrum 3 (3 * Real.log 2) = 9 * Real.log 2 ^ 2 := by
    unfold planckPhotonSpectrum
    rw [mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.exp_log (by norm_num)]
    ring
  rw [← hval]
  exact planckPhotonTail_hasDerivAt_of_interval_representation 3 (3 * Real.log 2)
    (sqPhotonTail 3 (3 * Real.log 2)) (by norm_num) hg
    (continuousOn_planckPhotonSpectrum 3 _ (by norm_num) hg)
    (planckPhotonTail_interval_representation 3 _ (by norm_num) hg)

end Coelestis.MaterialsResponse
