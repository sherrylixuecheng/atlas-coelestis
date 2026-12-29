import Coelestis.DFT.LevyPerdewCompactDensityDilation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A one-dimensional smooth nonzero bump realizes the L¹ curve and has unit pointwise
dilation tangent at its center. Its tangent integral vanishes. -/

set_option autoImplicit false

namespace Coelestis.DFT

open MeasureTheory Metric
open QM.ManyBody.CoordinateScaling

example : ∃ (ρ : Site 1 → ℝ) (u : ℝ → (Site 1 →₁[volume] ℝ))
    (hTangent : Integrable (densityDilationTangent ρ)),
    densityDilationTangent ρ 0 = 1 ∧ (∫ x, densityDilationTangent ρ x) = 0 ∧
      HasDerivAt u (hTangent.toL1 (densityDilationTangent ρ)) 1 := by
  obtain ⟨ρ, _, hSupp, hρ, _, hOne⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (ball_mem_nhds (0 : Site 1) (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨u, hTangent, _, hDeriv⟩ :=
    exists_scaleDensity_hasDerivAt_L1_of_contDiff_hasCompactSupport ρ hρ hSupp
  refine ⟨ρ, u, hTangent, ?_,
    integral_densityDilationTangent_eq_zero_of_contDiff_hasCompactSupport ρ hρ hSupp, hDeriv⟩
  simp [densityDilationTangent, hOne]

end Coelestis.DFT
