import Coelestis.DFT.LevyPerdewVirialFunctional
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
  have hDilation : HasDerivAt (fun γ : ℝ => γ • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hF : HasFDerivAt ρ (fderiv ℝ ρ x) ((1 : ℝ) • x) := by
    simpa using hρ.hasFDerivAt
  have hPow : HasDerivAt (fun γ : ℝ => γ ^ d) (d : ℝ) 1 := by
    simpa using hasDerivAt_pow d (1 : ℝ)
  have hRho : HasDerivAt (fun γ : ℝ => ρ (γ • x)) (fderiv ℝ ρ x x) 1 :=
    hF.comp_hasDerivAt 1 hDilation
  have h := hPow.mul hRho
  change HasDerivAt (fun γ : ℝ => γ ^ d * ρ (γ • x))
    ((d : ℝ) * ρ ((1 : ℝ) • x) + (1 : ℝ) ^ d * fderiv ℝ ρ x x) 1 at h
  simpa only [one_smul, one_pow, one_mul, densityDilationTangent, scaleDensity] using h

/-- The dilation curve is differentiable in L¹ under a dominated slope bound. -/
theorem scaleDensity_hasDerivAt_L1 (ρ : Site d → ℝ)
    (u : ℝ → (Site d →₁[volume] ℝ)) (hReg : DensityDilationRegularity ρ)
    (hRep : ∀ᶠ γ : ℝ in 𝓝 1, ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ) :
    HasDerivAt u (hReg.tangent_integrable.toL1 (densityDilationTangent ρ)) 1 := by
  let G := hReg.tangent_integrable.toL1 (densityDilationTangent ρ)
  let q (γ : ℝ) (x : Site d) := slope (fun s => scaleDensity s ρ x) 1 γ
  let error (γ : ℝ) (x : Site d) : ℝ := ‖q γ x - densityDilationTangent ρ x‖
  have hRepOne := hRep.self_of_nhds
  have hAE : ∀ᶠ γ : ℝ in 𝓝[≠] 1, (fun x => (slope u 1 γ - G) x) =ᵐ[volume]
      fun x => q γ x - densityDilationTangent ρ x := by
    filter_upwards [hRep.filter_mono nhdsWithin_le_nhds] with γ hγ
    rw [slope_def_module]
    filter_upwards [Lp.coeFn_sub ((γ - 1)⁻¹ • (u γ - u 1)) G,
      Lp.coeFn_smul (γ - 1)⁻¹ (u γ - u 1), Lp.coeFn_sub (u γ) (u 1),
      hγ, hRepOne, hReg.tangent_integrable.coeFn_toL1] with x hx hs hsub hγx h1x hG
    rw [hx, Pi.sub_apply, hs, Pi.smul_apply, hsub, Pi.sub_apply, hγx, h1x, hG]
    simp only [q, slope_def_module]
  have hMeas : ∀ᶠ γ : ℝ in 𝓝[≠] 1, AEStronglyMeasurable (error γ) volume := by
    filter_upwards [hAE] with γ hγ
    apply (Lp.aestronglyMeasurable (slope u 1 γ - G)).norm.congr
    filter_upwards [hγ] with x hx
    exact congrArg norm hx
  obtain ⟨bound, hBoundInt, hBound⟩ := hReg.dominated_slopes
  have hErrorBound : ∀ᶠ γ : ℝ in 𝓝[≠] 1, ∀ᵐ x : Site d,
      ‖error γ x‖ ≤ bound x + ‖densityDilationTangent ρ x‖ := by
    filter_upwards [hBound] with γ hγ
    filter_upwards [hγ] with x hx
    rw [show ‖error γ x‖ = ‖q γ x - densityDilationTangent ρ x‖ from
      Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add hx le_rfl)
  have hErrorPoint : ∀ᵐ x : Site d, Tendsto (fun γ => error γ x) (𝓝[≠] 1) (𝓝 0) := by
    filter_upwards [hReg.differentiable] with x hx
    have h := (scaleDensity_hasDerivAt_one ρ x hx).tendsto_slope
    simpa [error, q] using
      (h.sub (tendsto_const_nhds (x := densityDilationTangent ρ x))).norm
  have hIntegral : Tendsto (fun γ => ∫ x, error γ x) (𝓝[≠] 1) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun x => bound x + ‖densityDilationTangent ρ x‖)
        hMeas hErrorBound (hBoundInt.add hReg.tangent_integrable.norm) hErrorPoint
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_dist_tendsto_zero]
  apply hIntegral.congr'
  filter_upwards [hAE] with γ hγ
  change (∫ x, error γ x) = dist (slope u 1 γ) G
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [hγ] with x hx
  exact congrArg norm hx.symm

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
  have hU := scaleDensity_hasDerivAt_L1 ρ u hReg hRep
  have hF := hDerivative.comp_hasDerivAt 1 hU hDomain
  have hA := A.hasFDerivAt.comp_hasDerivAt 1 hU
  have hEq : (fun γ => E (scaleDensity γ ρ) - scaledDensityPairing ρ v γ) =ᶠ[𝓝 1]
      fun γ => F (u γ) - A (u γ) := by
    filter_upwards [hRep, hEnergy] with γ hγ hE
    have hPair : A (u γ) = scaledDensityPairing ρ v γ := by
      rw [(hPotential _).2, scaledDensityPairing]
      apply integral_congr_ae
      filter_upwards [hγ] with x hx
      rw [hx]
    rw [hE, hPair]
  simpa only [sub_self, Function.comp_apply] using (hF.sub hA).congr_of_eventuallyEq hEq

end Coelestis.DFT
