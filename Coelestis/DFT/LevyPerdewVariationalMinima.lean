import Coelestis.DFT.LevyPerdewVirialFunctional

/-!
# DF-22 · The XC virial from two local density-variation minima

For a fixed density, compare the interacting total density energy with
the total energy of a scaled interacting minimizing trial state. The
trial-state upper bound touches at unit scale. An interacting local
minimum therefore gives stationarity of the differentiable trial total,
without imposing differentiability of the interacting search energy.
The noninteracting local minimum and the exact kinetic scaling law give
the KS virial by the same one-variable argument.

The two virials yield the XC virial in the external-potential minus
KS-potential form, with the Hartree energy explicit. The fixed-potential
pairings are differentiated using regularity of the potentials along the
dilation. Existence of the supplied trial minimizer and of the two local
density minima, and a separate Hartree-potential virial identity, remain
outside this statement.

Catalogue parent: DF-22. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open Filter MeasureTheory
open scoped Topology
open QM.ManyBody.CoordinateScaling DFT.Continuum.General.Scaling

variable {d : ℕ}

/-- Change of variables: `∫ ρ_γ v = ∫ ρ(r) v(r/γ)` for `γ > 0`. -/
private theorem minima_scaledDensityPairing_eq (ρ v : Site d → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    scaledDensityPairing ρ v γ = ∫ r, ρ r * v (γ⁻¹ • r) := by
  have hComp := Measure.integral_comp_smul_of_nonneg (volume : Measure (Site d))
    (fun r => ρ r * v (γ⁻¹ • r)) γ (hR := hγ.le)
  simp only [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul, Module.finrank_fin_fun,
    smul_eq_mul] at hComp
  unfold scaledDensityPairing scaleDensity
  simp_rw [mul_assoc]
  rw [integral_const_mul, hComp]
  field_simp

/-- The pairing derivative at unit scale is minus the virial. -/
private theorem minima_scaledDensityPairing_hasDerivAt (ρ v : Site d → ℝ)
    (hPotential : SiteVirialRegularity ρ v) :
    HasDerivAt (scaledDensityPairing ρ v) (-siteVirial ρ v) 1 := by
  obtain ⟨s, hs, bound, hBoundInt, hLip⟩ := hPotential.domination
  have hInv : HasDerivAt (fun γ : ℝ => γ⁻¹) (-1) 1 := by
    simpa using hasDerivAt_inv (𝕜 := ℝ) (x := 1) one_ne_zero
  have hPoint : ∀ᵐ r : Site d, HasDerivAt (fun γ : ℝ => ρ r * v (γ⁻¹ • r))
      (-(ρ r * fderiv ℝ v r r)) 1 := by
    filter_upwards [hPotential.differentiable] with r hr
    have hRadial : HasDerivAt (fun γ : ℝ => γ⁻¹ • r) (-r) 1 := by
      simpa using hInv.smul_const r
    have hV : HasFDerivAt v (fderiv ℝ v r) ((1 : ℝ)⁻¹ • r) := by
      simpa using hr.hasFDerivAt
    simpa [mul_neg] using (hV.comp_hasDerivAt 1 hRadial).const_mul (ρ r)
  have hInt : Integrable (fun r : Site d => ρ r * v ((1 : ℝ)⁻¹ • r)) := by
    simpa using hPotential.pairing_integrable
  have hDeriv := (hasDerivAt_integral_of_dominated_loc_of_lip hs hPotential.pairing_measurable
    hInt hPotential.virial_measurable.neg hLip hBoundInt hPoint).2
  have hEq : (fun γ => ∫ r, ρ r * v (γ⁻¹ • r)) =ᶠ[𝓝 (1 : ℝ)] scaledDensityPairing ρ v := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with γ hγ
    exact (minima_scaledDensityPairing_eq ρ v hγ).symm
  simp only [Pi.neg_apply] at hDeriv
  rw [integral_neg] at hDeriv
  exact hDeriv.congr_of_eventuallyEq hEq.symm

/-- Contact of the interacting trial upper bound and exact kinetic
scaling turn the two local minima into virial identities. -/
theorem levyPerdew_virials_of_trial_contact
    (F Fs Pext Ps : ℝ → ℝ) (T W Ts Vext Vs : ℝ)
    (hUpper : ∀ᶠ γ : ℝ in 𝓝 1, F γ ≤ γ ^ 2 * T + γ * W)
    (hContact : F 1 = T + W)
    (hScale : Fs =ᶠ[𝓝 (1 : ℝ)] fun γ => γ ^ 2 * Ts)
    (hExt : HasDerivAt Pext (-Vext) 1) (hVs : HasDerivAt Ps (-Vs) 1)
    (hInteracting : IsLocalMin (fun γ => F γ + Pext γ) 1)
    (hNoninteracting : IsLocalMin (fun γ => Fs γ + Ps γ) 1) :
    2 * T + W = Vext ∧ 2 * Ts = Vs := by
  have hTrialMin : IsLocalMin (fun γ : ℝ => γ ^ 2 * T + γ * W + Pext γ) 1 := by
    filter_upwards [hInteracting, hUpper] with γ hMin hUp
    change F 1 + Pext 1 ≤ F γ + Pext γ at hMin
    norm_num only [one_pow, one_mul]
    rw [← hContact]
    linarith only [hMin, hUp]
  have hKineticMin : IsLocalMin (fun γ : ℝ => γ ^ 2 * Ts + Ps γ) 1 := by
    have hScale1 : Fs 1 = (1 : ℝ) ^ 2 * Ts := hScale.eq_of_nhds
    filter_upwards [hNoninteracting, hScale] with γ hMin hScaleγ
    change Fs 1 + Ps 1 ≤ Fs γ + Ps γ at hMin
    rw [← hScale1, ← hScaleγ]
    exact hMin
  have hSquare (c : ℝ) : HasDerivAt (fun γ : ℝ => γ ^ 2 * c) (2 * c) 1 := by
    simpa using ((hasDerivAt_id (1 : ℝ)).pow 2).mul_const c
  have hLinear : HasDerivAt (fun γ : ℝ => γ * W) W 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const W
  have hInteractingZero := hTrialMin.hasDerivAt_eq_zero (((hSquare T).add hLinear).add hExt)
  have hNoninteractingZero := hKineticMin.hasDerivAt_eq_zero ((hSquare Ts).add hVs)
  exact ⟨by linarith only [hInteractingZero], by linarith only [hNoninteractingZero]⟩

/-- A common density locally minimizing the interacting and KS energies
along dilation gives the XC virial with the Hartree energy explicit. -/
theorem levyPerdew_xc_virial_of_local_density_minima
    (n : ℕ) (w : PairKernel d) (ρ vExt vKS : Site d → ℝ)
    (hExt : SiteVirialRegularity ρ vExt) (hKS : SiteVirialRegularity ρ vKS)
    (s : Trial n w ρ) (hContact : cost n w ρ 1 s = functional n w ρ 1)
    (hBounded : ∀ᶠ γ : ℝ in 𝓝 1, BoundedSearch n w (scaleDensity γ ρ) 1)
    (hInteracting : IsLocalMin
      (fun γ => functional n w (scaleDensity γ ρ) 1 + scaledDensityPairing ρ vExt γ) 1)
    (hNoninteracting : IsLocalMin
      (fun γ => kineticEnergy n w (scaleDensity γ ρ) + scaledDensityPairing ρ vKS γ) 1) :
    xcEnergy n w ρ + (s.val.kinetic - kineticEnergy n w ρ) =
      siteVirial ρ vExt - siteVirial ρ vKS - hartree w ρ := by
  have hUpper : ∀ᶠ γ : ℝ in 𝓝 1, functional n w (scaleDensity γ ρ) 1 ≤
      γ ^ 2 * s.val.kinetic + γ * s.val.interaction w := by
    filter_upwards [hBounded, lt_mem_nhds (zero_lt_one' ℝ)] with γ hb hγ
    have hTrial := ciInf_le hb (trialEquiv n w ρ hγ s)
    change functional n w (scaleDensity γ ρ) 1 ≤
      (s.val.scale hγ).kinetic + 1 * (s.val.scale hγ).interaction w at hTrial
    rw [s.val.kinetic_scale, s.val.interaction_scale, one_mul] at hTrial
    exact hTrial
  have hContact' : functional n w ρ 1 = s.val.kinetic + s.val.interaction w := by
    simpa only [cost, one_mul] using hContact.symm
  have hDensityOne : scaleDensity 1 ρ = ρ := by
    funext x
    simp only [scaleDensity, one_pow, one_smul, one_mul]
  have hScaledContact : functional n w (scaleDensity 1 ρ) 1 =
      s.val.kinetic + s.val.interaction w := by
    rw [hDensityOne]
    exact hContact'
  have hScale : (fun γ => kineticEnergy n w (scaleDensity γ ρ)) =ᶠ[𝓝 (1 : ℝ)]
      (fun γ => γ ^ 2 * kineticEnergy n w ρ) := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with γ hγ
    exact kinetic_scale n w ρ hγ
  have hPair := levyPerdew_virials_of_trial_contact
    (fun γ => functional n w (scaleDensity γ ρ) 1)
    (fun γ => kineticEnergy n w (scaleDensity γ ρ))
    (scaledDensityPairing ρ vExt) (scaledDensityPairing ρ vKS)
    s.val.kinetic (s.val.interaction w) (kineticEnergy n w ρ)
    (siteVirial ρ vExt) (siteVirial ρ vKS)
    hUpper hScaledContact hScale
    (minima_scaledDensityPairing_hasDerivAt ρ vExt hExt)
    (minima_scaledDensityPairing_hasDerivAt ρ vKS hKS)
    hInteracting hNoninteracting
  unfold xcEnergy
  linarith only [hPair.1, hPair.2, hContact']

end Coelestis.DFT
