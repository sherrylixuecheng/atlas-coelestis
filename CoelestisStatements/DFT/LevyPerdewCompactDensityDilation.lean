import CoelestisStatements.DFT.LevyPerdewDensityVariation
import Mathlib.Analysis.Calculus.MeanValue

/-!
# DF-22 · Compact density dilation and fixed-particle-number pairing

For a C¹ compactly supported density, coordinate dilation has an integrable
difference-quotient bound near unit scale. This gives a realized L¹ derivative.
The dilation preserves the integral, so its tangent pairs to zero with constants
and the tangent–potential pairing is unchanged by a constant shift of potential.
No representability of the test density or differentiability of the energy
functional is assumed. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory Set Metric
open scoped Topology
open QM.ManyBody.CoordinateScaling

variable {d : ℕ}

/-- C¹ compactly supported densities satisfy the dominated slope criterion for L¹ dilation. -/
theorem densityDilationRegularity_of_contDiff_hasCompactSupport (ρ : Site d → ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hSupp : HasCompactSupport ρ) :
    DensityDilationRegularity ρ := by
  sorry

/-- The positive-scale densities of a C¹ compactly supported function have a realized L¹
curve differentiable at unit scale with the usual dilation tangent. -/
theorem exists_scaleDensity_hasDerivAt_L1_of_contDiff_hasCompactSupport (ρ : Site d → ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hSupp : HasCompactSupport ρ) :
    ∃ (u : ℝ → (Site d →₁[volume] ℝ))
      (hTangent : Integrable (densityDilationTangent ρ)),
      (∀ γ : ℝ, 0 < γ → ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ) ∧
        HasDerivAt u (hTangent.toL1 (densityDilationTangent ρ)) 1 := by
  sorry

/-- The compact density dilation tangent has zero integral. -/
theorem integral_densityDilationTangent_eq_zero_of_contDiff_hasCompactSupport (ρ : Site d → ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hSupp : HasCompactSupport ρ) :
    (∫ x, densityDilationTangent ρ x) = 0 := by
  sorry

/-- Adding a spatial constant to the potential leaves its pairing with the compact density
dilation tangent invariant. -/
theorem densityDilationTangent_pairing_add_const (ρ v : Site d → ℝ) (c : ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hSupp : HasCompactSupport ρ)
    (hPair : Integrable (fun x => densityDilationTangent ρ x * v x)) :
    (∫ x, densityDilationTangent ρ x * (v x + c)) =
      ∫ x, densityDilationTangent ρ x * v x := by
  sorry

end Coelestis.DFT
