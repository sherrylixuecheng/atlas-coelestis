import Coelestis.Electrochemistry.Cottrell
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# CE-09 · Interfacial mass transfer: film, penetration and surface-renewal theories (proof)

Proofs of the statements in `CoelestisStatements/ChemicalEngineering/InterfacialMassTransfer.lean`,
under the same names. Catalogue id CE-09.

**Proof sketch.** *Film.* CE-09.1 is CE-06.5 `slab_flux` with `L = δ`, rewritten as
`(D/δ)(cᵢ − c_b)`. For CE-09.2 the uniform flux and `D > 0` give `c′ = (c_b − cᵢ)/δ` on the open
film; the mean value theorem on `[0, x]` then gives `c(x) − cᵢ = x (c_b − cᵢ)/δ`.
*Penetration.* The profile is the constant `cᵢ` plus EC-16's Cottrell profile with bulk value
`c_b − cᵢ`, so the diffusion equation, the interfacial value and both limits are EC-16.1–EC-16.4,
and the surface gradient `(c_b − cᵢ)/√(π D t)` is EC-16.5 (itself DD-06's diffusion couple). For
`t ≤ 0` the definition gives `√(D t) = 0`, the profile is constant and both sides of the flux
formula vanish, so `J(t, 0) = √(D/(π t)) (cᵢ − c_b)` holds for every real `t`. Writing
`√(D/(π t)) = √(D/π) t^{−1/2}` for `t ≥ 0`, the exposure-time average is Mathlib's `integral_rpow`
(`∫₀^{tₑ} t^{−1/2} dt = 2√tₑ`). *Surface renewal.* The age-weighted flux is
`s √(D/π) (cᵢ − c_b) ∫₀^∞ t^{1/2 − 1} e^{−s t} dt`, and Mathlib's
`integral_rpow_mul_exp_neg_mul_Ioi` with `Real.Gamma_one_half_eq` gives `(1/s)^{1/2} √π`; the
normalisation of the age density is `integral_exp_mul_Ioi`.
-/

namespace Coelestis.ChemicalEngineering

set_option autoImplicit false

open Real Set Filter Topology MeasureTheory Coelestis.DefectsDiffusion Coelestis.Electrochemistry

/-- Film-theory mass-transfer coefficient `k = D/δ` for a stagnant film of thickness `δ`. -/
noncomputable def filmCoefficient (D δ : ℝ) : ℝ := D / δ

/-- Penetration-theory profile `c(t, x) = cᵢ + (c_b − cᵢ) erf(x / (2√(D t)))` in a liquid
occupying `x > 0`, with interfacial concentration `cᵢ` and bulk concentration `c_b` (DD-06's `erf`). -/
noncomputable def penetrationProfile (cᵢ c_b D t x : ℝ) : ℝ :=
  cᵢ + (c_b - cᵢ) * erf (x / (2 * Real.sqrt (D * t)))

/-- Exposure-time-averaged penetration coefficient `k = 2√(D/(π tₑ))`. -/
noncomputable def penetrationCoefficient (D tₑ : ℝ) : ℝ := 2 * Real.sqrt (D / (π * tₑ))

/-- Surface-renewal coefficient `k = √(D s)` for renewal rate `s`. -/
noncomputable def surfaceRenewalCoefficient (D s : ℝ) : ℝ := Real.sqrt (D * s)

/-- CE-09.1 (film theory: flux). For `D > 0`, a steady profile across a stagnant film `0 ≤ x ≤ δ` (`δ > 0`),
continuous on the closed film, C² inside it, with divergence-free Fick flux inside it,
interfacial concentration `c(0) = cᵢ` and bulk concentration `c(δ) = c_b`, carries the flux
`J = (D/δ)(cᵢ − c_b)`: the mass-transfer coefficient is `k = D/δ`. -/
theorem film_flux {D δ cᵢ c_b : ℝ} {c : ℝ → ℝ} (_hD : 0 < D) (hδ : 0 < δ)
    (hcont : ContinuousOn c (Icc 0 δ)) (hc : ContDiffOn ℝ 2 c (Ioo 0 δ))
    (hss : ∀ x ∈ Ioo 0 δ, deriv (intrinsicFlux (fun _ => D) c) x = 0)
    (h0 : c 0 = cᵢ) (hδc : c δ = c_b) :
    ∀ x ∈ Ioo 0 δ, intrinsicFlux (fun _ => D) c x = filmCoefficient D δ * (cᵢ - c_b) := by
  intro x hx
  rw [slab_flux hδ hcont hc hss h0 hδc x hx, filmCoefficient]
  ring

/-- CE-09.2 (film theory: linear profile). Under the hypotheses of CE-09.1, the
profile is linear across the closed film: `c(x) = cᵢ + (c_b − cᵢ) x/δ` for `0 ≤ x ≤ δ`. -/
theorem film_profile_linear {D δ cᵢ c_b : ℝ} {c : ℝ → ℝ} (hD : 0 < D) (hδ : 0 < δ)
    (hcont : ContinuousOn c (Icc 0 δ)) (hc : ContDiffOn ℝ 2 c (Ioo 0 δ))
    (hss : ∀ x ∈ Ioo 0 δ, deriv (intrinsicFlux (fun _ => D) c) x = 0)
    (h0 : c 0 = cᵢ) (hδc : c δ = c_b) :
    ∀ x ∈ Icc 0 δ, c x = cᵢ + (c_b - cᵢ) * x / δ := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hxpos
  · simp [h0]
  have hslope : ∀ y ∈ Ioo 0 δ, deriv c y = (c_b - cᵢ) / δ := by
    intro y hy
    have := film_flux hD hδ hcont hc hss h0 hδc y hy
    rw [intrinsicFlux, filmCoefficient] at this
    field_simp at this ⊢
    linarith
  have hsub : Icc 0 x ⊆ Icc 0 δ := Icc_subset_Icc le_rfl hx.2
  have hdiff : DifferentiableOn ℝ c (Ioo 0 x) :=
    (hc.differentiableOn (by norm_num)).mono (Ioo_subset_Ioo le_rfl hx.2)
  obtain ⟨ξ, hξ, hξs⟩ := exists_deriv_eq_slope c hxpos (hcont.mono hsub) hdiff
  rw [hslope ξ ⟨hξ.1, hξ.2.trans_le hx.2⟩, h0, sub_zero] at hξs
  field_simp at hξs
  field_simp
  linarith

private lemma penetrationProfile_eq (cᵢ c_b D t : ℝ) :
    penetrationProfile cᵢ c_b D t = fun x => cᵢ + cottrellProfile (c_b - cᵢ) D t x := by
  funext x; rfl

/-- CE-09.3 (penetration theory: diffusion equation). For `D > 0`, `t > 0` the penetration
profile is C² in `x` and satisfies `∂c/∂t = D ∂²c/∂x²` at every `(t, x)`. -/
theorem penetration_diffusion_equation {cᵢ c_b D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (penetrationProfile cᵢ c_b D t) ∧
      HasDerivAt (fun s => penetrationProfile cᵢ c_b D s x)
        (D * deriv (deriv (penetrationProfile cᵢ c_b D t)) x) t := by
  obtain ⟨hC, hT⟩ := cottrell_diffusion_equation (cStar := c_b - cᵢ) hD ht x
  have hd : deriv (penetrationProfile cᵢ c_b D t) = deriv (cottrellProfile (c_b - cᵢ) D t) := by
    funext y; rw [penetrationProfile_eq]; exact deriv_const_add cᵢ
  refine ⟨?_, ?_⟩
  · rw [penetrationProfile_eq]; exact contDiff_const.add hC
  · rw [hd]
    exact hT.const_add cᵢ

/-- CE-09.4 (penetration theory: interface). The interfacial concentration is `c(t, 0) = cᵢ`. -/
theorem penetration_surface (cᵢ c_b D t : ℝ) : penetrationProfile cᵢ c_b D t 0 = cᵢ := by
  simp [penetrationProfile, erf]

/-- CE-09.5 (penetration theory: semi-infinite liquid). For `D > 0`, `t > 0`, `c(t, x) → c_b`
as `x → ∞`. -/
theorem penetration_tendsto_bulk {cᵢ c_b D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Tendsto (penetrationProfile cᵢ c_b D t) atTop (𝓝 c_b) := by
  rw [penetrationProfile_eq]
  have := (cottrell_tendsto_bulk (cStar := c_b - cᵢ) hD ht).const_add cᵢ
  simpa using this

/-- CE-09.6 (penetration theory: initial state). For `D > 0` and every depth `x > 0`,
`c(t, x) → c_b` as `t → 0⁺`. -/
theorem penetration_tendsto_initial {cᵢ c_b D x : ℝ} (hD : 0 < D) (hx : 0 < x) :
    Tendsto (fun t => penetrationProfile cᵢ c_b D t x) (𝓝[>] 0) (𝓝 c_b) := by
  have := (cottrell_tendsto_initial (cStar := c_b - cᵢ) hD hx).const_add cᵢ
  simpa [penetrationProfile_eq] using this

/-- The surface flux formula holds for every real `t` (for `t ≤ 0` both sides are `0`). -/
lemma penetration_flux_all {cᵢ c_b D : ℝ} (hD : 0 < D) (t : ℝ) :
    intrinsicFlux (fun _ => D) (penetrationProfile cᵢ c_b D t) 0 =
      Real.sqrt (D / (π * t)) * (cᵢ - c_b) := by
  rcases le_or_gt t 0 with ht | ht
  · have h0 : Real.sqrt (D * t) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hD.le ht)
    have h1 : Real.sqrt (D / (π * t)) = 0 :=
      Real.sqrt_eq_zero_of_nonpos
        (div_nonpos_of_nonneg_of_nonpos hD.le (mul_nonpos_of_nonneg_of_nonpos pi_pos.le ht))
    have hc : penetrationProfile cᵢ c_b D t = fun _ => cᵢ := by
      funext y; simp [penetrationProfile, h0, erf]
    rw [intrinsicFlux, hc, h1]; simp
  · have hg := (cottrell_surface_gradient (cStar := c_b - cᵢ) hD ht).const_add cᵢ
    rw [← penetrationProfile_eq] at hg
    rw [intrinsicFlux, hg.deriv]
    have hpt : 0 < Real.sqrt (π * t) := Real.sqrt_pos.mpr (by positivity)
    have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
    have hs : Real.sqrt (π * D * t) = Real.sqrt D * Real.sqrt (π * t) := by
      rw [← Real.sqrt_mul hD.le]; congr 1; ring
    rw [hs, Real.sqrt_div hD.le]
    field_simp
    rw [Real.sq_sqrt hD.le]
    ring

/-- CE-09.7 (penetration theory: instantaneous flux). For `D > 0`, `t > 0` the Fick flux into the
liquid at the interface is `J(t, 0) = √(D/(π t)) (cᵢ − c_b)`. -/
theorem penetration_surface_flux {cᵢ c_b D t : ℝ} (hD : 0 < D) (_ht : 0 < t) :
    intrinsicFlux (fun _ => D) (penetrationProfile cᵢ c_b D t) 0 =
      Real.sqrt (D / (π * t)) * (cᵢ - c_b) :=
  penetration_flux_all hD t

/-- `√(D/(π t)) = √(D/π) · t^(−1/2)` for `t ≥ 0` (both sides vanish at `t = 0`). -/
private lemma sqrt_div_pi_mul_eq_rpow {D t : ℝ} (hD : 0 ≤ D) (ht : 0 ≤ t) :
    Real.sqrt (D / (π * t)) = Real.sqrt (D / π) * t ^ (-(1 / 2 : ℝ)) := by
  rw [show D / (π * t) = D / π / t by rw [div_div], Real.sqrt_div (div_nonneg hD pi_pos.le),
    Real.rpow_neg ht, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- CE-09.8 (penetration theory: average coefficient). For `D > 0` and exposure time `tₑ > 0`,
the interfacial flux averaged over `0 ≤ t ≤ tₑ` is `2√(D/(π tₑ)) (cᵢ − c_b)`. -/
theorem penetration_mean_flux {cᵢ c_b D tₑ : ℝ} (hD : 0 < D) (htₑ : 0 < tₑ) :
    (1 / tₑ) * ∫ t in (0 : ℝ)..tₑ, intrinsicFlux (fun _ => D) (penetrationProfile cᵢ c_b D t) 0 =
      penetrationCoefficient D tₑ * (cᵢ - c_b) := by
  simp_rw [penetration_flux_all hD]
  rw [intervalIntegral.integral_mul_const]
  have hcongr : ∫ t in (0 : ℝ)..tₑ, Real.sqrt (D / (π * t)) =
      ∫ t in (0 : ℝ)..tₑ, Real.sqrt (D / π) * t ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le htₑ.le] at ht
    exact sqrt_div_pi_mul_eq_rpow hD.le ht.1
  rw [hcongr, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2)))]
  rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num), sub_zero,
    ← Real.sqrt_eq_rpow, penetrationCoefficient,
    show D / (π * tₑ) = D / π / tₑ by rw [div_div], Real.sqrt_div (div_nonneg hD.le pi_pos.le)]
  have hst : 0 < Real.sqrt tₑ := Real.sqrt_pos.mpr htₑ
  have hsq : Real.sqrt tₑ ^ 2 = tₑ := Real.sq_sqrt htₑ.le
  rw [← hsq]
  field_simp
  simp only [Real.sqrt_sq hst.le]

/-- CE-09.9 (surface renewal: age distribution). For `s > 0` the surface-age density `s e^{−s t}`
on `t > 0` integrates to `1`. -/
theorem surfaceRenewal_age_normalized {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), s * Real.exp (-(s * t)) = 1 := by
  rw [integral_const_mul]
  have := integral_exp_mul_Ioi (a := -s) (by linarith) 0
  simp only [neg_mul, mul_zero, Real.exp_zero] at this
  rw [this]
  field_simp

/-- CE-09.10 (surface renewal: average coefficient). For `D > 0`, `s > 0`, the penetration flux
averaged over the surface-age density `s e^{−s t}` on `t > 0` is `√(D s) (cᵢ − c_b)`. -/
theorem surfaceRenewal_mean_flux {cᵢ c_b D s : ℝ} (hD : 0 < D) (hs : 0 < s) :
    ∫ t in Ioi (0 : ℝ), s * Real.exp (-(s * t)) *
        intrinsicFlux (fun _ => D) (penetrationProfile cᵢ c_b D t) 0 =
      surfaceRenewalCoefficient D s * (cᵢ - c_b) := by
  simp_rw [penetration_flux_all hD]
  have hcongr : ∫ t in Ioi (0 : ℝ), s * Real.exp (-(s * t)) * (Real.sqrt (D / (π * t)) * (cᵢ - c_b)) =
      ∫ t in Ioi (0 : ℝ), (s * Real.sqrt (D / π) * (cᵢ - c_b)) *
        (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(s * t))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [sqrt_div_pi_mul_eq_rpow hD.le (le_of_lt ht), show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
    ring
  rw [hcongr, integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hs,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, surfaceRenewalCoefficient,
    Real.sqrt_div hD.le, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul hD.le]
  have hpi : 0 < Real.sqrt π := Real.sqrt_pos.mpr pi_pos
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
  rw [← hsq]
  field_simp
  simp only [Real.sqrt_sq hss.le]
  ring

end Coelestis.ChemicalEngineering
