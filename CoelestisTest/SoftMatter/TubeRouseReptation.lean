import Coelestis.SoftMatter.TubeRouseReptation

/-! Joint witness for the Rouse hopping inputs and known values for the unit model. -/

set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Coelestis.SoftMatter

/-- A forward rate responding exponentially to the force against a unit
backward rate satisfies detailed balance and unit linear drag. -/
private theorem unitHopInputs :
    DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) 0 ∧
    (Real.exp =ᶠ[𝓝 (0 : ℝ)] fun f => Real.exp (1 * f / 1) * 1) ∧
    HasDerivAt (fun f => ∑ _ : Fin 1, (1 : ℝ) * (1 * (Real.exp f - 1))) 1 0 := by
  refine ⟨differentiableAt_const _, .of_forall (by simp), ?_⟩
  simpa using (Real.hasDerivAt_exp 0).sub_const 1

private theorem unitLaws :
    IsProbabilityMeasure (tubeExponentialHopLaw (Real.exp 0 + 1)) ∧
    IsProbabilityMeasure (tubeGaussianCoilLaw 1 1) := by
  constructor
  · have := isProbabilityMeasure_expMeasure
      (show 0 < Real.exp 0 + 1 by positivity)
    exact (Measure.isProbabilityMeasure_map_iff ENNReal.measurable_ofReal.aemeasurable).2
      inferInstance
  · unfold tubeGaussianCoilLaw
    have hSum : Measurable (fun segments : Fin 1 → ℝ => ∑ i, segments i) :=
      Finset.measurable_fun_sum Finset.univ (fun i _ => measurable_pi_apply i)
    exact (Measure.isProbabilityMeasure_map_iff hSum.aemeasurable).2 inferInstance

example : (∫⁻ t, t ∂tubeExponentialHopLaw 2) = ENNReal.ofReal (1 / 2) :=
  tube_exponential_hop_mean 2 (by norm_num)

example : (∫ x, x ^ 2 ∂tubeGaussianCoilLaw 1 1) = 1 / 3 := by
  simpa using (tube_gaussian_coil_moments 1 1).2.2

example : Real.exp 0 = 1 / (1 ^ 2 * 1 * (1 : ℕ)) := by
  exact (tube_rouse_unbiased_rate (N := 1) (by norm_num) 1 1 1
    (by norm_num) (by norm_num) (by norm_num) Real.exp (fun _ => 1)
    unitHopInputs.1 unitHopInputs.2.1 unitHopInputs.2.2).1

example :
    letI := unitLaws.1
    (∫ runs, tubeMidpointResetWait 1 0 runs ∂
      tubeResetMeasure (tubeExponentialHopLaw (Real.exp 0 + 1))) = 1 / 2 := by
  let _ := unitLaws.1
  let _ := unitLaws.2
  simpa using (tube_rouse_reptation 1 (by norm_num) 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) Real.exp (fun _ => 1)
    unitHopInputs.1 unitHopInputs.2.1 unitHopInputs.2.2
    (tubeExponentialHopLaw (Real.exp 0 + 1)) (tubeGaussianCoilLaw 1 1) rfl rfl).1

end Coelestis.SoftMatter
