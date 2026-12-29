import Coelestis.DFT.LevyPerdewDensityVariation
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
  classical
  have hFderiv := hρ.continuous_fderiv one_ne_zero
  have hTangentCont : Continuous (densityDilationTangent ρ) :=
    (continuous_const.mul hρ.continuous).add (hFderiv.clm_apply continuous_id)
  have hTangentSupp : HasCompactSupport (densityDilationTangent ρ) := by
    apply hSupp.mono'
    intro x hx
    by_contra hOut
    exact hx (by simp [densityDilationTangent, image_eq_zero_of_notMem_tsupport hOut,
      fderiv_of_notMem_tsupport ℝ hOut])
  refine ⟨Filter.Eventually.of_forall (fun x => hρ.differentiable one_ne_zero x),
    hTangentCont.integrable_of_hasCompactSupport hTangentSupp, ?_⟩
  obtain ⟨R, hR, hSupport⟩ :=
    (show IsCompact (tsupport ρ) from hSupp).isBounded.exists_pos_norm_le
  let I := Icc (1 / 2 : ℝ) (3 / 2)
  let B := closedBall (0 : Site d) (2 * R)
  let D (p : ℝ × Site d) :=
    (d : ℝ) * p.1 ^ (d - 1) * ρ (p.1 • p.2) +
      p.1 ^ d * fderiv ℝ ρ (p.1 • p.2) p.2
  have hSMul : Continuous (fun p : ℝ × Site d => p.1 • p.2) :=
    continuous_fst.smul continuous_snd
  have hDCont : Continuous D :=
    ((continuous_const.mul (continuous_fst.pow _)).mul (hρ.continuous.comp hSMul)).add
      ((continuous_fst.pow _).mul ((hFderiv.comp hSMul).clm_apply continuous_snd))
  have hDeriv (x : Site d) (s : ℝ) :
      HasDerivAt (fun γ => scaleDensity γ ρ x) (D (s, x)) s := by
    have hLine : HasDerivAt (fun γ : ℝ => γ • x) x s := by
      simpa using (hasDerivAt_id s).smul_const x
    have hRho := (hρ.differentiable one_ne_zero (s • x)).hasFDerivAt.comp_hasDerivAt s hLine
    exact (hasDerivAt_pow d s).mul hRho
  have hCompact : IsCompact (I ×ˢ B) := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hCompact.exists_bound_of_continuousOn hDCont.continuousOn
  have hOne : (1 : ℝ) ∈ I := by norm_num [I]
  have hBZero : 0 ∈ B := mem_closedBall_self (by positivity)
  have hCNonneg : 0 ≤ C := (norm_nonneg (D (1, 0))).trans (hC (1, 0) ⟨hOne, hBZero⟩)
  have hBMeas : MeasurableSet B := isClosed_closedBall.measurableSet
  refine ⟨B.indicator (fun _ => C), (integrable_indicator_iff hBMeas).2
    (integrableOn_const (isCompact_closedBall (0 : Site d) (2 * R)).measure_lt_top.ne), ?_⟩
  have hNearFull : ∀ᶠ γ : ℝ in 𝓝 1, γ ∈ I := by
    exact Icc_mem_nhds (by norm_num) (by norm_num)
  have hNear : ∀ᶠ γ : ℝ in 𝓝[≠] 1, γ ∈ I := hNearFull.filter_mono nhdsWithin_le_nhds
  filter_upwards [hNear] with γ hγ
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      have hDiff : ‖scaleDensity γ ρ x - scaleDensity 1 ρ x‖ ≤ C * ‖γ - 1‖ :=
        (convex_Icc (1 / 2 : ℝ) (3 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun s _ => (hDeriv x s).hasDerivWithinAt) (fun s hs => hC (s, x) ⟨hs, hx⟩) hOne hγ
      by_cases hγOne : γ = 1
      · simpa [hγOne] using hCNonneg
      have hNorm : ‖γ - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hγOne)
      rw [slope_def_module, norm_smul, norm_inv]
      calc
        ‖γ - 1‖⁻¹ * ‖scaleDensity γ ρ x - scaleDensity 1 ρ x‖
            ≤ ‖γ - 1‖⁻¹ * (C * ‖γ - 1‖) :=
          mul_le_mul_of_nonneg_left hDiff (inv_nonneg.mpr (norm_nonneg _))
        _ = C := by field_simp
    · rw [indicator_of_notMem hx]
      have hLarge : 2 * R < ‖x‖ := by
        simpa [B, Metric.mem_closedBall, dist_zero_right, not_le] using hx
      have hZero (s : ℝ) (hs : s ∈ I) : scaleDensity s ρ x = 0 := by
        have hLower : (1 / 2 : ℝ) ≤ s := hs.1
        have hSupportOutside : s • x ∉ tsupport ρ := by
          intro hMem
          have hSmall := hSupport _ hMem
          rw [norm_smul, Real.norm_of_nonneg (by linarith)] at hSmall
          have hProduct := mul_le_mul_of_nonneg_right hLower (norm_nonneg x)
          linarith
        simp [scaleDensity, image_eq_zero_of_notMem_tsupport hSupportOutside]
      simp [slope_def_module, hZero γ hγ, hZero 1 hOne]

/-- The positive-scale densities of a C¹ compactly supported function have a realized L¹
curve differentiable at unit scale with the usual dilation tangent. -/
theorem exists_scaleDensity_hasDerivAt_L1_of_contDiff_hasCompactSupport (ρ : Site d → ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hSupp : HasCompactSupport ρ) :
    ∃ (u : ℝ → (Site d →₁[volume] ℝ))
      (hTangent : Integrable (densityDilationTangent ρ)),
      (∀ γ : ℝ, 0 < γ → ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ) ∧
        HasDerivAt u (hTangent.toL1 (densityDilationTangent ρ)) 1 := by
  have hReg := densityDilationRegularity_of_contDiff_hasCompactSupport ρ hρ hSupp
  have hScaleInt (γ : ℝ) (hγ : 0 < γ) : Integrable (scaleDensity γ ρ) := by
    have hCont : Continuous (fun x : Site d => ρ (γ • x)) :=
      hρ.continuous.comp (continuous_const_smul γ)
    exact (hCont.integrable_of_hasCompactSupport (hSupp.comp_smul hγ.ne')).const_mul _
  let u (γ : ℝ) : Site d →₁[volume] ℝ :=
    if hγ : 0 < γ then (hScaleInt γ hγ).toL1 (scaleDensity γ ρ) else 0
  have hRep (γ : ℝ) (hγ : 0 < γ) : ⇑(u γ) =ᵐ[volume] scaleDensity γ ρ := by
    simpa only [u, dite_eq_left hγ] using (hScaleInt γ hγ).coeFn_toL1
  refine ⟨u, hReg.tangent_integrable, hRep, scaleDensity_hasDerivAt_L1 ρ u hReg ?_⟩
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with γ hγ
  exact hRep γ hγ

/-- The compact density dilation tangent has zero integral. -/
theorem integral_densityDilationTangent_eq_zero_of_contDiff_hasCompactSupport (ρ : Site d → ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hSupp : HasCompactSupport ρ) :
    (∫ x, densityDilationTangent ρ x) = 0 := by
  obtain ⟨u, hTangent, hRep, hDeriv⟩ :=
    exists_scaleDensity_hasDerivAt_L1_of_contDiff_hasCompactSupport ρ hρ hSupp
  let M : (Site d →₁[volume] ℝ) →L[ℝ] ℝ := L1.integralCLM
  have hMass (γ : ℝ) (hγ : 0 < γ) : M (u γ) = ∫ x, ρ x := by
    have hComp := Measure.integral_comp_smul_of_nonneg (volume : Measure (Site d)) ρ γ
      (hR := hγ.le)
    change L1.integralCLM (u γ) = _
    rw [← L1.integral_eq, L1.integral_eq_integral, integral_congr_ae (hRep γ hγ)]
    simp only [scaleDensity, integral_const_mul, hComp, Module.finrank_fin_fun, smul_eq_mul]
    field_simp
  have hMassDeriv := M.hasFDerivAt.comp_hasDerivAt 1 hDeriv
  have hEq : (fun _ : ℝ => ∫ x, ρ x) =ᶠ[𝓝 1] fun γ => M (u γ) := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with γ hγ
    exact (hMass γ hγ).symm
  have hZero := (hMassDeriv.congr_of_eventuallyEq hEq).unique (hasDerivAt_const 1 (∫ x, ρ x))
  change L1.integralCLM (hTangent.toL1 (densityDilationTangent ρ)) = 0 at hZero
  rw [← L1.integral_eq, L1.integral_eq_integral, integral_congr_ae hTangent.coeFn_toL1] at hZero
  exact hZero

/-- Adding a spatial constant to the potential leaves its pairing with the compact density
dilation tangent invariant. -/
theorem densityDilationTangent_pairing_add_const (ρ v : Site d → ℝ) (c : ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hSupp : HasCompactSupport ρ)
    (hPair : Integrable (fun x => densityDilationTangent ρ x * v x)) :
    (∫ x, densityDilationTangent ρ x * (v x + c)) =
      ∫ x, densityDilationTangent ρ x * v x := by
  have hTangent :=
    (densityDilationRegularity_of_contDiff_hasCompactSupport ρ hρ hSupp).tangent_integrable
  simp_rw [mul_add]
  rw [integral_add hPair (hTangent.mul_const c), integral_mul_const,
    integral_densityDilationTangent_eq_zero_of_contDiff_hasCompactSupport ρ hρ hSupp, zero_mul,
    add_zero]

end Coelestis.DFT
