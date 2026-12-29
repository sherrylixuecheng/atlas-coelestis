import Coelestis.Plasma.LorentzianForcedResponse
import Coelestis.Plasma.LorentzianKineticReconstruction

/-!
# Lorentzian linear response for independently chosen velocity widths (PL-101)

A single nonzero spatial Fourier mode evolves about a normalized Lorentzian
equilibrium. The initial perturbation is a scaled normalized Lorentzian
whose width can differ from the equilibrium width. The causal sine kernel
can be integrated exactly against the exponential free-streaming density.
The result contains a separate exponential term with the initial width
and a damped oscillatory term with the equilibrium width. The proof uses
one-dimensional linearized dynamics and nonnegative time.
-/

set_option autoImplicit false
open MeasureTheory Coelestis.Elasticity

namespace Coelestis.Plasma

/-- Response to an initial Lorentzian with streaming rate b about a
Lorentzian equilibrium with streaming rate a. -/
noncomputable def lorentzianWidthResponse (a b ω : ℝ) (C : ℂ) (t : ℝ) : ℂ :=
  let d := a - b
  C * (((d ^ 2 * Real.exp (-b * t) +
    Real.exp (-a * t) * (ω ^ 2 * Real.cos (ω * t) + ω * d * Real.sin (ω * t))) /
      (d ^ 2 + ω ^ 2) : ℝ) : ℂ)

/-- Exact density of a causal Lorentzian memory solution for exponential
free-streaming data. The denominator is positive for nonzero ω. -/
theorem lorentzian_volterra_width_response (ρ : ℝ → ℂ) (a b ω : ℝ) (C : ℂ)
    (hρ : Continuous ρ) (hω : ω ≠ 0)
    (hLaw : ∀ u : ℝ, 0 ≤ u → ρ u = (Real.exp (-b * u) : ℂ) * C +
      ∫ s in (0 : ℝ)..u, (-(ω : ℂ)^2) * ((u-s : ℝ) : ℂ) *
        (Real.exp (-a*(u-s)) : ℂ) * ρ s)
    (t : ℝ) (ht : 0 ≤ t) :
    ρ t = lorentzianWidthResponse a b ω C t := by
  let d := a - b
  let g := fun u : ℝ => (Real.exp (-b * u) : ℂ) * C
  have hg : Continuous g := by unfold g; fun_prop
  have hD : d ^ 2 + ω ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg d) (sq_pos_of_ne_zero hω)).ne'
  let F := fun s : ℝ => Real.exp (d * s) *
    (d * Real.sin (ω * (t - s)) + ω * Real.cos (ω * (t - s))) / (d ^ 2 + ω ^ 2)
  have hF (s : ℝ) : HasDerivAt F (Real.exp (d * s) * Real.sin (ω * (t - s))) s := by
    have he : HasDerivAt (fun x => Real.exp (d * x)) (Real.exp (d * s) * d) s :=
      by simpa only [mul_one] using ((hasDerivAt_id' s).const_mul d).exp
    have hp := ((hasDerivAt_id' s).const_sub t).const_mul ω
    refine ((he.mul ((hp.sin.const_mul d).add (hp.cos.const_mul ω))).div_const
      (d ^ 2 + ω ^ 2)).congr_deriv ?_
    simp only [Pi.add_apply, mul_neg, mul_one, neg_mul]
    field_simp [hD]
    ring
  have hFTC :
      (∫ s in (0 : ℝ)..t, Real.exp (d * s) * Real.sin (ω * (t - s))) =
        (ω * Real.exp (d * t) - d * Real.sin (ω * t) - ω * Real.cos (ω * t)) /
          (d ^ 2 + ω ^ 2) := by
    have hcont : Continuous (fun s => Real.exp (d * s) * Real.sin (ω * (t - s))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      (hcont.intervalIntegrable 0 t)]
    simp [F]
    ring
  have hIntegrand (s : ℝ) : lorentzianSineKernel a ω (t - s) * g s =
      ((Real.exp (d * s) * Real.sin (ω * (t - s)) : ℝ) : ℂ) *
        ((Real.exp (-a * t) : ℂ) * C) := by
    simp only [lorentzianSineKernel, g, Complex.ofReal_mul]
    have he : Real.exp (-a * (t - s)) * Real.exp (-b * s) =
        Real.exp (d * s) * Real.exp (-a * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [d]
      ring
    have he' := congrArg (fun x : ℝ => (x : ℂ)) he
    simp only [Complex.ofReal_mul] at he'
    linear_combination
      ((Real.sin (ω * (t - s)) : ℂ) * C) * he'
  rw [lorentzian_forced_response ρ g a ω hρ hg hLaw t ht]
  simp_rw [hIntegrand]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, hFTC]
  have he : Real.exp (d * t) * Real.exp (-a * t) = Real.exp (-b * t) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [d]
    ring
  have he' := congrArg (fun x : ℝ => (x : ℂ)) he
  simp only [Complex.ofReal_mul] at he'
  have hDc : ((d ^ 2 + ω ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD
  change _ = C * (((d ^ 2 * Real.exp (-b * t) +
    Real.exp (-a * t) * (ω ^ 2 * Real.cos (ω * t) + ω * d * Real.sin (ω * t))) /
      (d ^ 2 + ω ^ 2) : ℝ) : ℂ)
  unfold g
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow] at hDc ⊢
  field_simp [hDc]
  simp only [mul_comm t d, mul_comm t a, neg_mul] at he' ⊢
  linear_combination -(ω : ℂ) ^ 2 * C * he'

/-- A classical self-consistent Fourier mode realizes the width-dependent
density at each nonnegative time. Both widths are positive. -/
theorem lorentzian_kinetic_width_response (w w₀ k ω : ℝ) (C : ℂ)
    (hw : 0 < w) (hw₀ : 0 < w₀) (hk : k ≠ 0) (hω : ω ≠ 0) :
    ∃ f : ℝ → ℝ → ℂ, (∀ v, f 0 v = pnLorentzianSlope w₀ v * C) ∧
      (∀ v s : ℝ, 0 ≤ s → HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
            lorentzianEquilibriumDerivative w v -
          (Complex.I * k * (v : ℂ)) * f s v) s) ∧
      ∀ t : ℝ, 0 ≤ t → (∫ v : ℝ, f t v) =
        lorentzianWidthResponse (w * |k|) (w₀ * |k|) ω C t := by
  let f₀ := fun v : ℝ => pnLorentzianSlope w₀ v * C
  let a := w * |k|
  let b := w₀ * |k|
  let g := fun u : ℝ => (Real.exp (-b * u) : ℂ) * C
  have hLor : Integrable (pnLorentzianSlope w₀) := by
    have h := (integrable_inv_one_add_mul_sq (b := w₀⁻¹) (inv_ne_zero hw₀.ne')).const_mul
      ((Real.pi * w₀)⁻¹)
    apply (h.ofReal (𝕜 := ℂ)).congr
    filter_upwards with v
    unfold pnLorentzianSlope
    congr 1
    have hD : Real.pi * (w₀ ^ 2 + v ^ 2) ≠ 0 := by positivity
    apply (eq_div_iff hD).2
    field_simp [hw₀.ne', Real.pi_ne_zero]
  have hf₀ : Integrable f₀ := hLor.mul_const C
  have hg : Continuous g := by unfold g; fun_prop
  obtain ⟨ρ, hρ, hLaw, -⟩ := lorentzian_volterra_solvability g a ω hg
  have hStream (t : ℝ) (ht : 0 ≤ t) : lorentzianFreeDensity f₀ k t = g t := by
    unfold lorentzianFreeDensity f₀
    simp_rw [← mul_assoc]
    rw [MeasureTheory.integral_mul_const, lorentzian_streaming_transform w₀ k t hw₀ ht]
  let f := lorentzianKineticMode f₀ ρ w k ω
  have hDensity (t : ℝ) (ht : 0 ≤ t) : (∫ v : ℝ, f t v) = ρ t := by
    rw [lorentzianKineticMode_density f₀ ρ w k ω t hw hk ht hf₀ hρ, hStream t ht]
    exact (hLaw t ht).symm
  refine ⟨f, fun v => ?_, fun v s hs => ?_, fun t ht => ?_⟩
  · simp [f, lorentzianKineticMode, f₀]
  · rw [hDensity s hs]
    exact lorentzianKineticMode_hasDerivAt f₀ ρ w k ω hρ s v
  · rw [hDensity t ht]
    exact lorentzian_volterra_width_response ρ a b ω C hρ hω hLaw t ht

end Coelestis.Plasma
