import CoelestisStatements.Elasticity.PeierlsLorentzianFourier
import CoelestisStatements.Plasma.LorentzianKineticKernel

/-!
# PL-08 · Memory kernel of the normalized Lorentzian equilibrium

The normalized Lorentzian Fourier transform already established for EA-10
is evaluated at the kinetic angular frequency. The Lorentzian and its
derivative are integrable, and the two velocity boundary terms vanish.
Hence Fourier integration by parts yields the explicit memory kernel
for real nonzero wave number and nonnegative time lag. This establishes
the equilibrium response; the initial data and the self-consistent
evolution remain separate steps.
-/

set_option autoImplicit false

open MeasureTheory Filter Coelestis.Elasticity
open scoped Topology FourierTransform InnerProductSpace

namespace Coelestis.Plasma

/-- Velocity derivative of the normalized Lorentzian. -/
noncomputable def lorentzianEquilibriumDerivative (w v : ℝ) : ℂ :=
  (((w / (Real.pi * (w ^ 2 + v ^ 2))) * (-2 * v / (w ^ 2 + v ^ 2)) : ℝ) : ℂ)

/-- Evaluate the streaming characteristic function at wave number times lag. -/
theorem lorentzian_streaming_transform (w k τ : ℝ) (hw : 0 < w) (hτ : 0 ≤ τ) :
    (∫ v : ℝ, Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) * pnLorentzianSlope w v) =
      (Real.exp (-(w * |k|) * τ) : ℂ) := by
  let ξ := k * τ / (2 * Real.pi)
  have hp : 0 < 2 * Real.pi := by positivity
  have h := congrFun (pn_lorentzian_fourier w hw) ξ
  rw [Real.fourier_eq'] at h
  have hphase (v : ℝ) :
      ((↑(-2 * Real.pi * ⟪v, ξ⟫_ℝ) : ℂ) * Complex.I) =
        -(Complex.I * k * τ) * (v : ℂ) := by
    have he : -2 * Real.pi * ⟪v, ξ⟫_ℝ = -(k * τ * v) := by
      rw [show ⟪v, ξ⟫_ℝ = ξ * v by simp [RCLike.inner_apply]]
      dsimp [ξ]
      field_simp [Real.pi_ne_zero] <;> ring
    rw [he]
    push_cast
    ring
  have hscale : -(2 * Real.pi * w) * |ξ| = -(w * |k|) * τ := by
    dsimp [ξ]
    rw [abs_div, abs_mul, abs_of_nonneg hτ, abs_of_pos hp]
    field_simp [Real.pi_ne_zero] <;> ring
  simpa only [hphase, smul_eq_mul, hscale] using h

/-- The self-consistent memory kernel, with every velocity boundary and
integrability condition verified for the Lorentzian equilibrium. -/
theorem lorentzian_equilibrium_kinetic_memory (w k τ ω : ℝ)
    (hw : 0 < w) (hk : k ≠ 0) (hτ : 0 ≤ τ) :
    (-(ω : ℂ) ^ 2 / (Complex.I * k)) *
      (∫ v : ℝ, Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) *
        lorentzianEquilibriumDerivative w v) =
      -(ω : ℂ) ^ 2 * τ * (Real.exp (-(w * |k|) * τ) : ℂ) := by
  let f := pnLorentzianSlope w
  let df := lorentzianEquilibriumDerivative w
  let W := fun v : ℝ => Complex.exp (-(Complex.I * k * τ) * (v : ℂ))
  have hden (v : ℝ) : 0 < w ^ 2 + v ^ 2 := by positivity
  have hDeriv (v : ℝ) : HasDerivAt f (df v) v := by
    have hD : HasDerivAt (fun x : ℝ => w ^ 2 + x ^ 2) (2 * v) v := by
      simpa [id, Pi.pow_apply] using ((hasDerivAt_id v).pow 2).const_add (w ^ 2)
    have h := ((hasDerivAt_const v w).div (hD.const_mul Real.pi)
      (mul_ne_zero Real.pi_ne_zero (hden v).ne')).ofReal_comp
    apply h.congr_deriv
    unfold df lorentzianEquilibriumDerivative
    congr 1
    field_simp [Real.pi_ne_zero, (hden v).ne'] <;> ring
  have hLor : Integrable f := by
    have h := (integrable_inv_one_add_mul_sq (b := w⁻¹) (inv_ne_zero hw.ne')).const_mul
      ((Real.pi * w)⁻¹)
    apply (h.ofReal (𝕜 := ℂ)).congr
    filter_upwards with v
    unfold f pnLorentzianSlope
    congr 1
    have hD : Real.pi * (w ^ 2 + v ^ 2) ≠ 0 := by positivity
    apply (eq_div_iff hD).2
    field_simp [hw.ne', Real.pi_ne_zero] <;> ring
  have hW (v : ℝ) : ‖W v‖ = 1 := by
    simp [W, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hcontW : Continuous W := by unfold W; fun_prop
  have hcontf : Continuous f := continuous_iff_continuousAt.mpr
    (fun v => (hDeriv v).continuousAt)
  have hcontdf : Continuous df := by
    have hc : Continuous (fun v : ℝ => w ^ 2 + v ^ 2) := continuous_const.add (continuous_id.pow 2)
    have h₁ : Continuous (fun v : ℝ => w / (Real.pi * (w ^ 2 + v ^ 2))) :=
      continuous_const.div (continuous_const.mul hc)
        (fun v => mul_ne_zero Real.pi_ne_zero (hden v).ne')
    have h₂ : Continuous (fun v : ℝ => -2 * v / (w ^ 2 + v ^ 2)) :=
      (continuous_const.mul continuous_id).div hc (fun v => (hden v).ne')
    exact Complex.continuous_ofReal.comp (h₁.mul h₂)
  have hInt : Integrable (fun v => W v * f v) :=
    hLor.mono (hcontW.mul hcontf).aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [norm_mul, hW, one_mul])
  have hdInt : Integrable (fun v => W v * df v) := by
    apply (hLor.norm.mul_const w⁻¹).mono' (hcontW.mul hcontdf).aestronglyMeasurable
    refine Eventually.of_forall fun v => ?_
    change ‖W v * df v‖ ≤ ‖f v‖ * w⁻¹
    rw [norm_mul, hW, one_mul]
    have hr : |-2 * v / (w ^ 2 + v ^ 2)| ≤ w⁻¹ := by
      rw [abs_div, abs_mul, abs_of_pos (hden v), div_le_iff₀ (hden v),
        ← div_eq_inv_mul, le_div_iff₀ hw]
      norm_num
      nlinarith [sq_nonneg (|v| - w), sq_abs v]
    change ‖df v‖ ≤ ‖f v‖ * w⁻¹
    unfold f df pnLorentzianSlope lorentzianEquilibriumDerivative
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hr (abs_nonneg _)
  have hfpos : Tendsto f atTop (𝓝 0) := by
    have hv : Tendsto (fun v : ℝ => Real.pi * (w ^ 2 + v ^ 2)) atTop atTop :=
      (tendsto_atTop_mono (fun v : ℝ => le_add_of_nonneg_left (sq_nonneg w))
        (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))).const_mul_atTop Real.pi_pos
    have hi := tendsto_inv_atTop_zero.comp hv
    have hl : Tendsto (fun v : ℝ => w * (Real.pi * (w ^ 2 + v ^ 2))⁻¹) atTop (𝓝 0) := by
      simpa using hi.const_mul w
    have hh := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hl
    change Tendsto (fun v : ℝ => ((w / (Real.pi * (w ^ 2 + v ^ 2)) : ℝ) : ℂ)) atTop (𝓝 0)
    simpa only [div_eq_mul_inv, Function.comp_def, Complex.ofReal_zero] using hh
  have hfneg : Tendsto f atBot (𝓝 0) := by
    change Tendsto (fun v : ℝ => ((w / (Real.pi * (w ^ 2 + v ^ 2)) : ℝ) : ℂ)) atBot (𝓝 0)
    simpa only [Function.comp_def, f, pnLorentzianSlope, neg_sq] using
      (hfpos.comp tendsto_neg_atBot_atTop)
  have hphaseLimit {l : Filter ℝ} (hf : Tendsto f l (𝓝 0)) :
      Tendsto (fun v => W v * f v) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero] at hf ⊢
    simpa only [norm_mul, hW, one_mul] using hf
  exact lorentzian_kinetic_memory f df k τ (w * |k|) ω hk hDeriv hInt hdInt
    (hphaseLimit hfpos) (hphaseLimit hfneg) (lorentzian_streaming_transform w k τ hw hτ)

end Coelestis.Plasma
