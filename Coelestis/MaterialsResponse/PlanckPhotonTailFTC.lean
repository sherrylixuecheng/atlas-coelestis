import Coelestis.MaterialsResponse.PlanckPhotonTailDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! MR-15 conditional FTC for the full Planck photon tail. -/

set_option autoImplicit false
open MeasureTheory Set
open scoped Topology
namespace Coelestis.MaterialsResponse

theorem planckPhotonTail_hasDerivAt_of_interval_representation
    (T g C : ℝ) (hT : 0 < T) (hg : 0 < g)
    (hcont : ContinuousOn (planckPhotonSpectrum T) (Ici g))
    (hRep : ∀ x ∈ Ici g, sqPhotonTail T x =
      C - ∫ e in g..x, planckPhotonSpectrum T e) :
    HasDerivWithinAt (sqPhotonTail T) (-planckPhotonSpectrum T g) (Ici g) g := by
  have hgcont : ContinuousAt (planckPhotonSpectrum T) g := by
    unfold planckPhotonSpectrum
    apply (continuousAt_id.pow 2).div
    · exact (Real.continuous_exp.continuousAt.comp (continuousAt_id.div_const T)).sub continuousAt_const
    · exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hg hT)))
  have hm : Measurable (planckPhotonSpectrum T) := by
    unfold planckPhotonSpectrum
    fun_prop
  have hInt : IntervalIntegrable (planckPhotonSpectrum T) volume g g := by
    simp
  have hDerivInt' : HasDerivAt (fun u => ∫ x in g..u, planckPhotonSpectrum T x)
      (planckPhotonSpectrum T g) g :=
    intervalIntegral.integral_hasDerivAt_right hInt
      hm.stronglyMeasurable.stronglyMeasurableAtFilter hgcont
  have hDeriv : HasDerivAt (fun u => C - ∫ e in g..u, planckPhotonSpectrum T e)
      (-planckPhotonSpectrum T g) g := by
    convert (hasDerivAt_const g C).sub hDerivInt' using 1 <;> simp
  have hEq : (fun x => sqPhotonTail T x) =ᶠ[𝓝[Ici g] g]
      (fun x => C - ∫ e in g..x, planckPhotonSpectrum T e) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hRep x hx
  exact hDeriv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hEq
    (mem_Ici.mpr le_rfl)

end Coelestis.MaterialsResponse
