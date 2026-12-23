import Coelestis.MaterialsResponse.PlanckPhotonTailIntervalRepresentation

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.MaterialsResponse

example (x : ℝ) (hx : 1 ≤ x) :
    sqPhotonTail 1 x = sqPhotonTail 1 1 -
      ∫ e in (1 : ℝ)..x, planckPhotonSpectrum 1 e :=
  planckPhotonTail_interval_representation 1 1 (by norm_num) (by norm_num) x hx

example (g : ℝ) (hg : 0 < g) :
    HasDerivWithinAt (sqPhotonTail 1) (-planckPhotonSpectrum 1 g) (Ici g) g :=
  planckPhotonTail_hasDerivAt 1 g (by norm_num) hg


/-- Non-unit temperature `T = 3`, gap `g = 2`, evaluation point `x = 5`. -/
example : sqPhotonTail 3 5 = sqPhotonTail 3 2 - ∫ e in (2 : ℝ)..5, planckPhotonSpectrum 3 e :=
  planckPhotonTail_interval_representation 3 2 (by norm_num) (by norm_num) 5 (by norm_num)

/-- The removed window has positive photon number: `N(5) < N(2)` at `T = 3`. -/
example : 0 < ∫ e in (2 : ℝ)..5, planckPhotonSpectrum 3 e := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · refine ((continuousOn_planckPhotonSpectrum 3 2 (by norm_num) (by norm_num)).mono ?_).intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact hx.1
  · intro x hx
    unfold planckPhotonSpectrum
    have hx0 : 0 < x := by linarith [hx.1]
    have : 1 < Real.exp (x / 3) := Real.one_lt_exp_iff.mpr (by positivity)
    apply div_pos (by positivity)
    linarith
  · norm_num

end Coelestis.MaterialsResponse
