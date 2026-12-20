import Coelestis.MaterialsResponse.ShockleyQueisserGlobalMaximum

/-! MR-15 analytic foundation for full Planck photon tails. -/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

theorem continuousOn_planckPhotonSpectrum (T g : ℝ) (hT : 0 < T) (hg : 0 < g) :
    ContinuousOn (planckPhotonSpectrum T) (Ici g) := by
  change ContinuousOn (fun e : ℝ => e ^ 2 / (Real.exp (e / T) - 1)) (Ici g)
  have hnum : Continuous (fun e : ℝ => e ^ 2) := continuous_id.pow 2
  have hden : Continuous (fun e : ℝ => Real.exp (e / T) - 1) :=
    (Real.continuous_exp.comp (continuous_id.div_const T)).sub continuous_const
  refine hnum.continuousOn.div hden.continuousOn ?_
  intro e he
  exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (div_pos (lt_of_lt_of_le hg he) hT)))

theorem planckPhotonTail_properties (T : ℝ) (hT : 0 < T) :
    ContinuousOn (sqPhotonTail T) (Ici 0) ∧
      AntitoneOn (sqPhotonTail T) (Ici 0) ∧
      ∀ g : ℝ, 0 ≤ g → 0 < sqPhotonTail T g := by
  exact sq_tail_properties hT

end Coelestis.MaterialsResponse
