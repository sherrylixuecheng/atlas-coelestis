import CoelestisStatements.DFT.LevyPerdewVirialFunctional
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# DF-22 · Differentiating the density dilation in L¹

The tangent of the particle-number-preserving dilation
`ρ_γ(x) = γ^d ρ(γx)` at unit scale is `d ρ(x) + Dρ(x)[x]`.
Almost-everywhere differentiability and an integrable bound for the
difference quotients lift this pointwise result to the L¹ curve.
A supplied relative Fréchet derivative on a density domain in L¹,
represented by a potential pairing, makes the energy-minus-pairing curve
stationary. This is the variation required by the fixed-potential virial
arguments for exchange and exchange–correlation. The energy realization
and its derivative on the density domain are assumed. Existence of a
constrained-search minimizer is separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory Set
open scoped Topology
open QM.ManyBody.CoordinateScaling

variable {d : ℕ}

/-- The pointwise tangent of the coordinate dilation at scale one. -/
noncomputable def densityDilationTangent (ρ : Site d → ℝ) (x : Site d) : ℝ :=
  (d : ℝ) * ρ x + fderiv ℝ ρ x x

/-- Regularity for norm differentiation of the scaled densities at unit scale. -/
structure DensityDilationRegularity (ρ : Site d → ℝ) : Prop where
  differentiable : ∀ᵐ x : Site d, DifferentiableAt ℝ ρ x
  tangent_integrable : Integrable (densityDilationTangent ρ)
  dominated_slopes : ∃ bound : Site d → ℝ, Integrable bound ∧
    ∀ᶠ γ : ℝ in 𝓝[≠] 1, ∀ᵐ x : Site d,
      ‖slope (fun s => scaleDensity s ρ x) 1 γ‖ ≤ bound x

/-- A pointwise density derivative gives the explicit tangent to the dilation curve. -/
theorem scaleDensity_hasDerivAt_one (ρ : Site d → ℝ) (x : Site d)
    (hρ : DifferentiableAt ℝ ρ x) :
    HasDerivAt (fun γ => scaleDensity γ ρ x) (densityDilationTangent ρ x) 1 := by
  sorry

/-- The dilation curve is differentiable in L¹ under a dominated slope bound. -/
theorem scaleDensity_hasDerivAt_L1 (ρ : Site d → ℝ)
    (u : ℝ → (Site d →₁[volume] ℝ)) (hReg : DensityDilationRegularity ρ)
    (hRep : ∀ᶠ γ : ℝ in 𝓝 1, ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ) :
    HasDerivAt u (hReg.tangent_integrable.toL1 (densityDilationTangent ρ)) 1 := by
  sorry

/-- A Fréchet derivative represented by a potential gives stationarity of the scaled energy
minus its fixed-potential pairing. The L¹ energy agrees with the given density functional on
the dilation curve near unit scale, where the curve stays in the derivative's domain. -/
theorem levyPerdew_variation_of_L1_functional_derivative (E : (Site d → ℝ) → ℝ)
    (ρ v : Site d → ℝ) (u : ℝ → (Site d →₁[volume] ℝ))
    (F : (Site d →₁[volume] ℝ) → ℝ) (A : (Site d →₁[volume] ℝ) →L[ℝ] ℝ)
    (S : Set (Site d →₁[volume] ℝ)) (hReg : DensityDilationRegularity ρ)
    (hRep : ∀ᶠ γ : ℝ in 𝓝 1, ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ)
    (hEnergy : ∀ᶠ γ : ℝ in 𝓝 1, F (u γ) = E (scaleDensity γ ρ))
    (hDomain : ∀ᶠ γ : ℝ in 𝓝 1, u γ ∈ S)
    (hDerivative : HasFDerivWithinAt F A S (u 1))
    (hPotential : ∀ η : Site d →₁[volume] ℝ,
      Integrable (fun x => η x * v x) ∧ A η = ∫ x, η x * v x) :
    HasDerivAt (fun γ => E (scaleDensity γ ρ) - scaledDensityPairing ρ v γ) 0 1 := by
  sorry

end Coelestis.DFT
