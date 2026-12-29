import CoelestisStatements.DFT.LevyPerdewDensityVariation
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Calculus.MeanValue

/-!
# DF-22 · Density dilation with integrable power tails

A C¹ density on the finite-dimensional coordinate space has an L¹
dilation derivative when the density and its derivative in the radial
direction are bounded by a common power tail of exponent above the
dimension. A half-scale copy of the integrable weight bounds the
difference quotients uniformly for scales close to one. This supplies
DF-37's domination and a realized L¹ curve for positive scales, including
for noncompact densities. No energy functional derivative or
representability hypothesis is needed for the density-curve result.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory Set
open scoped Topology
open QM.ManyBody.CoordinateScaling

variable {d : ℕ}

/-- Power decay above the spatial dimension for the density and its radial
derivative supplies the dominated-slope criterion. -/
theorem densityDilationRegularity_of_power_tail (ρ : Site d → ℝ) (p C : ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hp : (d : ℝ) < p) (hC : 0 ≤ C)
    (hTail : ∀ x, ‖ρ x‖ + ‖fderiv ℝ ρ x x‖ ≤ C * (1 + ‖x‖) ^ (-p)) :
    DensityDilationRegularity ρ := by
  sorry

/-- The positive-scale densities with integrable power tails have a realized L¹
curve with the usual dilation tangent at unit scale. -/
theorem exists_scaleDensity_hasDerivAt_L1_of_power_tail (ρ : Site d → ℝ) (p C : ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hp : (d : ℝ) < p) (hC : 0 ≤ C)
    (hTail : ∀ x, ‖ρ x‖ + ‖fderiv ℝ ρ x x‖ ≤ C * (1 + ‖x‖) ^ (-p)) :
    ∃ (u : ℝ → (Site d →₁[volume] ℝ))
      (hTangent : Integrable (densityDilationTangent ρ)),
      (∀ γ : ℝ, 0 < γ → ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ) ∧
        HasDerivAt u (hTangent.toL1 (densityDilationTangent ρ)) 1 := by
  sorry

end Coelestis.DFT
