import Coelestis.Plasma.LorentzianDensityStability
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# PL-08 · Inverse-time damping with one integrable velocity derivative

A positive-width Lorentzian equilibrium gives an exponentially bounded
causal sine resolvent. On the positive time axis the weighted response
with weight 1+t is controlled by the same weighted free input and the
first time moment of the exponential kernel. The Fourier derivative
identity supplies the required input bound if the initial velocity
profile is differentiable and both the profile and its derivative are
integrable. The result is for the existing explicit linear density
response of a single nonzero spatial mode. Other equilibria, nonlinear
damping and decay of the full velocity distribution are separate.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped FourierTransform

namespace Coelestis.Plasma

/-- The sine resolvent preserves the inverse-time free-density bound. -/
theorem lorentzian_causal_density_inverse_time (a ω B : ℝ) (ha : 0 < a) (hB : 0 ≤ B)
    (g : ℝ → ℂ) (hg : Continuous g) (t : ℝ) (ht : 0 ≤ t)
    (hInput : ∀ s ∈ Icc 0 t, (1 + s) * ‖g s‖ ≤ B) :
    (1 + t) * ‖lorentzianCausalDensityResponse a ω g t‖ ≤
      (1 + |ω| * (1 / a + 1 / a ^ 2)) * B := by
  let K (s : ℝ) := lorentzianSineKernel a ω (t - s)
  let e (s : ℝ) := Real.exp (-a * (t - s))
  let W (s : ℝ) := (1 + t - s) * e s
  let P (s : ℝ) := e s * ((1 + t - s) / a + 1 / a ^ 2)
  have hK : Continuous K := by unfold K lorentzianSineKernel; fun_prop
  have hW : Continuous W := by unfold W e; fun_prop
  have hEnvelope (s : ℝ) : ‖K s‖ ≤ e s := by
    simp only [K, e, lorentzianSineKernel, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)
  have hPoint (s : ℝ) (hs : s ∈ Icc 0 t) : (1 + t) * ‖K s * g s‖ ≤ B * W s := by
    have hstime : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hWeight : 1 + t ≤ (1 + (t - s)) * (1 + s) := by
      nlinarith only [mul_nonneg hstime hs.1]
    have hW₀ : 0 ≤ W s := by
      unfold W e
      exact mul_nonneg (by linarith only [hstime]) (Real.exp_pos _).le
    calc
      _ ≤ (1 + t) * (e s * ‖g s‖) := by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hEnvelope s) (norm_nonneg _)) (by positivity)
      _ ≤ ((1 + (t - s)) * (1 + s)) * (e s * ‖g s‖) :=
        mul_le_mul_of_nonneg_right hWeight (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
      _ = W s * ((1 + s) * ‖g s‖) := by unfold W; ring
      _ ≤ B * W s := by rw [mul_comm B]; exact mul_le_mul_of_nonneg_left (hInput s hs) hW₀
  have hP (s : ℝ) : HasDerivAt P (W s) s := by
    have hE := (((hasDerivAt_id' s).const_sub t).const_mul (-a)).exp
    have hLinear := (((hasDerivAt_id' s).const_sub (1 + t)).div_const a).add_const (1 / a ^ 2)
    apply (hE.mul hLinear).congr_deriv
    dsimp only [W, e]
    field_simp [ha.ne'] <;> ring
  have hInt : (∫ s in (0 : ℝ)..t, W s) ≤ 1 / a + 1 / a ^ 2 := by
    have hP0 : 0 ≤ P 0 := by simp only [P, e, sub_zero]; positivity
    have hPt : P t = 1 / a + 1 / a ^ 2 := by
      simp [P, e, show 1 + t - t = 1 by ring]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hP s)
        (hW.intervalIntegrable 0 t), hPt]
    exact sub_le_self _ hP0
  have hMem : (1 + t) * ‖∫ s in (0 : ℝ)..t, K s * g s‖ ≤ B * (1 / a + 1 / a ^ 2) := by
    calc
      _ ≤ (1 + t) * (∫ s in (0 : ℝ)..t, ‖K s * g s‖) :=
        mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht)
          (by positivity)
      _ = ∫ s in (0 : ℝ)..t, (1 + t) * ‖K s * g s‖ := by rw [intervalIntegral.integral_const_mul]
      _ ≤ ∫ s in (0 : ℝ)..t, B * W s :=
        intervalIntegral.integral_mono_on ht
          (((hK.mul hg).norm.const_mul (1 + t)).intervalIntegrable 0 t)
          ((hW.const_mul B).intervalIntegrable 0 t) hPoint
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left hInt hB
  change (1 + t) * ‖g t - (ω : ℂ) * (∫ s in (0 : ℝ)..t, K s * g s)‖ ≤ _
  calc
    _ ≤ (1 + t) * (‖g t‖ + ‖(ω : ℂ) * (∫ s in (0 : ℝ)..t, K s * g s)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ = (1 + t) * ‖g t‖ + |ω| * ((1 + t) * ‖∫ s in (0 : ℝ)..t, K s * g s‖) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      ring
    _ ≤ B + |ω| * (B * (1 / a + 1 / a ^ 2)) :=
      add_le_add (hInput t ⟨ht, le_rfl⟩) (mul_le_mul_of_nonneg_left hMem (abs_nonneg ω))
    _ = _ := by ring

/-- One integrable velocity derivative gives an explicit inverse-time
bound on the free-streaming density of a nonzero spatial Fourier mode. -/
theorem lorentzian_free_density_inverse_time (f : ℝ → ℂ) (k t : ℝ)
    (hk : k ≠ 0) (ht : 0 ≤ t) (hf : Integrable f) (hd : Differentiable ℝ f)
    (hdf : Integrable (deriv f)) :
    (1 + t) * ‖lorentzianFreeDensity f k t‖ ≤
      (∫ v, ‖f v‖) + (∫ v, ‖deriv f v‖) / |k| := by
  rw [lorentzian_free_fourier]
  let ξ := k / (2 * Real.pi) * t
  change (1 + t) * ‖𝓕 f ξ‖ ≤ _
  have hmult : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) =
      Complex.I * (k : ℂ) * (t : ℂ) := by
    unfold ξ
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'] <;> ring
  have hD := congrFun (Real.fourier_deriv hf hd hdf) ξ
  change 𝓕 (deriv f) ξ = (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) • (𝓕 f ξ) at hD
  rw [hmult, smul_eq_mul] at hD
  have hRate := Real.norm_fourier_le_integral_norm (deriv f) ξ
  rw [hD] at hRate
  simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul,
    abs_of_nonneg ht] at hRate
  have hLower : t * ‖𝓕 f ξ‖ ≤ (∫ v, ‖deriv f v‖) / |k| := by
    apply (le_div_iff₀ (abs_pos.mpr hk)).2
    convert hRate using 1 <;> ring
  rw [add_mul, one_mul]
  exact add_le_add (Real.norm_fourier_le_integral_norm f ξ) hLower

/-- Algebraic density damping for the explicit linear Lorentzian response. -/
theorem lorentzian_density_inverse_time (f : ℝ → ℂ) (w k ω t : ℝ)
    (hw : 0 < w) (hk : k ≠ 0) (ht : 0 ≤ t)
    (hf : Integrable f) (hd : Differentiable ℝ f) (hdf : Integrable (deriv f)) :
    let a := w * |k|
    (1 + t) * ‖lorentzianCausalDensityResponse a ω (lorentzianFreeDensity f k) t‖ ≤
      (1 + |ω| * (1 / a + 1 / a ^ 2)) *
        ((∫ v, ‖f v‖) + (∫ v, ‖deriv f v‖) / |k|) := by
  intro a
  have hB : 0 ≤ (∫ v, ‖f v‖) + (∫ v, ‖deriv f v‖) / |k| :=
    add_nonneg (integral_nonneg fun _ => norm_nonneg _)
      (div_nonneg (integral_nonneg fun _ => norm_nonneg _) (abs_nonneg _))
  exact lorentzian_causal_density_inverse_time a ω _ (mul_pos hw (abs_pos.mpr hk)) hB
    (lorentzianFreeDensity f k) (lorentzianFreeDensity_continuous f k hf) t ht
    (fun s hs => lorentzian_free_density_inverse_time f k s hk hs.1 hf hd hdf)

end Coelestis.Plasma
