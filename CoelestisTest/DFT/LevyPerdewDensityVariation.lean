import Coelestis.DFT.LevyPerdewDensityVariation

/-! A nonzero tangent for constant data and a compatible L¹ dilation of the zero density. -/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory
open scoped Topology
open QM.ManyBody.CoordinateScaling

example (x : Site 3) : densityDilationTangent (fun _ : Site 3 => (2 : ℝ)) x = 6 := by
  norm_num [densityDilationTangent, fderiv_const]

private theorem zeroRegularity : DensityDilationRegularity (fun _ : Site 1 => 0) := by
  have hTan : densityDilationTangent (fun _ : Site 1 => 0) = 0 := by
    funext x
    simp [densityDilationTangent]
  refine ⟨Filter.Eventually.of_forall (fun _ => differentiableAt_const _), ?_, ?_⟩
  · rw [hTan]
    exact integrable_zero _ _ _
  · refine ⟨0, integrable_zero _ _ _, Filter.Eventually.of_forall fun γ =>
      Filter.Eventually.of_forall fun x => ?_⟩
    simp [scaleDensity, slope_def_module]

example : HasDerivAt
    (fun γ => (0 : ℝ) - scaledDensityPairing (fun _ : Site 1 => 0) (fun _ => 0) γ) 0 1 := by
  exact levyPerdew_variation_of_L1_functional_derivative (fun _ => 0)
    (fun _ : Site 1 => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) 0 {0} zeroRegularity
    (Filter.Eventually.of_forall fun γ => by
      refine (Lp.coeFn_zero ℝ 1 (volume : Measure (Site 1))).trans ?_
      exact Filter.Eventually.of_forall fun x => by simp [scaleDensity])
    (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun _ => by simp)
    (hasFDerivWithinAt_const 0 0 {0})
    (fun _ => by simp)

end Coelestis.DFT
