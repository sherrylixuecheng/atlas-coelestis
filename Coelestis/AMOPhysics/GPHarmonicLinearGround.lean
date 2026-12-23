import Mathlib

/-!
# AM-27 · Linear one-dimensional harmonic-trap minimum

Use oscillator units and zero interaction. For real continuously
differentiable amplitudes with square-integrable amplitude, derivative,
and position-weighted amplitude, integration by parts completes the
energy to the square of the annihilation operator plus half the mass.
The explicit normalized positive Gaussian is the unique nonnegative
normalized amplitude attaining the lower bound.
The nonlinear variational existence and regularity problem is separate.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.AMOPhysics

noncomputable def gpLinearTrapEnergy (f df : ℝ → ℝ) : ℝ :=
  (∫ x : ℝ, (df x) ^ 2 + (x * f x) ^ 2) / 2

noncomputable def gpLinearTrapGaussian (x : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)

private theorem integrable_trap_product (u v : ℝ → ℝ)
    (hu : Integrable (fun x => u x ^ 2)) (hv : Integrable (fun x => v x ^ 2))
    (huem : AEStronglyMeasurable u volume) (hvem : AEStronglyMeasurable v volume) :
    Integrable (fun x => u x * v x) := by
  refine (hu.add hv).mono' (huem.mul hvem) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  change |u x| * |v x| ≤ u x ^ 2 + v x ^ 2
  nlinarith only [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x),
    sq_nonneg (u x), sq_nonneg (v x)]

theorem gp_linear_trap_square (f df : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : Continuous df)
    (hmass : Integrable (fun x => f x ^ 2))
    (hkin : Integrable (fun x => df x ^ 2))
    (htrap : Integrable (fun x => (x * f x) ^ 2)) :
    gpLinearTrapEnergy f df =
      (∫ x : ℝ, f x ^ 2) / 2 + (∫ x : ℝ, (df x + x * f x) ^ 2) / 2 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hxc := continuous_id.mul hc
  have hcross := integrable_trap_product (fun x => x * f x) df htrap hkin
    hxc.aestronglyMeasurable hdf.aestronglyMeasurable
  have hboundary := integrable_trap_product (fun x => x * f x) f htrap hmass
    hxc.aestronglyMeasurable hc.aestronglyMeasurable
  let v (x : ℝ) := f x ^ 2
  let dv (x : ℝ) := 2 * f x * df x
  have hv (x : ℝ) : HasDerivAt v (dv x) x := by
    simpa [v, dv, mul_assoc] using (hf x).fun_pow 2
  have hcv : Integrable ((id : ℝ → ℝ) * dv) := by
    convert hcross.const_mul 2 using 1
    funext x
    change x * (2 * f x * df x) = 2 * (x * f x * df x)
    ring
  have hmv : Integrable ((id : ℝ → ℝ) * v) := by
    convert hboundary using 1
    funext x
    change x * f x ^ 2 = x * f x * f x
    ring
  have hOne : Integrable ((fun _ : ℝ => (1 : ℝ)) * v) := by
    change Integrable ((1 : ℝ → ℝ) * v)
    rw [one_mul]
    exact hmass
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := id) (u' := fun _ => (1 : ℝ)) (v := v) (v' := dv)
    (fun x _ => hasDerivAt_id x) (fun x _ => hv x) hcv hOne hmv
  have hcrossEq : (∫ x : ℝ, 2 * (x * f x * df x)) = - ∫ x : ℝ, f x ^ 2 := by
    calc
      _ = ∫ x : ℝ, id x * dv x := by congr 1; funext x; dsimp [dv]; ring
      _ = _ := by simpa [v] using hibp
  have hsq (x : ℝ) : (df x + x * f x) ^ 2 =
      (df x ^ 2 + (x * f x) ^ 2) + 2 * (x * f x * df x) := by ring
  unfold gpLinearTrapEnergy
  simp_rw [hsq]
  have hsum : (∫ x : ℝ, df x ^ 2 + (x * f x) ^ 2 + 2 * (x * f x * df x)) =
      (∫ x : ℝ, df x ^ 2 + (x * f x) ^ 2) + (∫ x : ℝ, 2 * (x * f x * df x)) :=
    integral_add (hkin.add htrap) (hcross.const_mul 2)
  rw [hsum, hcrossEq]
  ring

theorem gp_linear_trap_lower_bound (f df : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : Continuous df)
    (hmass : Integrable (fun x => f x ^ 2))
    (hkin : Integrable (fun x => df x ^ 2))
    (htrap : Integrable (fun x => (x * f x) ^ 2))
    (hNorm : (∫ x : ℝ, f x ^ 2) = 1) :
    1 / 2 ≤ gpLinearTrapEnergy f df := by
  rw [gp_linear_trap_square f df hf hdf hmass hkin htrap, hNorm]
  have h := integral_nonneg (μ := volume) (fun x : ℝ => sq_nonneg (df x + x * f x))
  linarith

private theorem gpGaussian_deriv (x : ℝ) :
    HasDerivAt gpLinearTrapGaussian (-x * gpLinearTrapGaussian x) x := by
  have hinner : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1
    ring
  unfold gpLinearTrapGaussian
  apply (hinner.exp.const_mul (Real.sqrt (Real.sqrt Real.pi))⁻¹).congr_deriv
  ring

theorem gp_linear_trap_gaussian_minimizer :
    (∀ x, 0 < gpLinearTrapGaussian x) ∧
    (∀ x, HasDerivAt gpLinearTrapGaussian (-x * gpLinearTrapGaussian x) x) ∧
    Continuous (fun x => -x * gpLinearTrapGaussian x) ∧
    Integrable (fun x => gpLinearTrapGaussian x ^ 2) ∧
    Integrable (fun x => (-x * gpLinearTrapGaussian x) ^ 2) ∧
    Integrable (fun x => (x * gpLinearTrapGaussian x) ^ 2) ∧
    (∫ x : ℝ, gpLinearTrapGaussian x ^ 2) = 1 ∧
    gpLinearTrapEnergy gpLinearTrapGaussian (fun x => -x * gpLinearTrapGaussian x) = 1 / 2 := by
  let C := (Real.sqrt (Real.sqrt Real.pi))⁻¹
  have hC : 0 < C := by dsimp [C]; positivity
  have hC₂ : C ^ 2 = (Real.sqrt Real.pi)⁻¹ := by
    dsimp [C]
    rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hsq (x : ℝ) : gpLinearTrapGaussian x ^ 2 = C ^ 2 * Real.exp (-1 * x ^ 2) := by
    change (C * Real.exp (-(x ^ 2) / 2)) ^ 2 = _
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  have hmass : Integrable (fun x => gpLinearTrapGaussian x ^ 2) := by
    simp_rw [hsq]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul _
  have htrap : Integrable (fun x => (x * gpLinearTrapGaussian x) ^ 2) := by
    simp_rw [mul_pow, hsq, mul_left_comm _ (C ^ 2)]
    apply Integrable.const_mul
    simpa only [Real.rpow_two] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (by norm_num) (s := 2) (by norm_num))
  have hkin : Integrable (fun x => (-x * gpLinearTrapGaussian x) ^ 2) := by
    simpa only [neg_mul, neg_sq] using htrap
  have hc : Continuous (fun x => -x * gpLinearTrapGaussian x) := by
    unfold gpLinearTrapGaussian
    fun_prop
  have hnorm : (∫ x : ℝ, gpLinearTrapGaussian x ^ 2) = 1 := by
    simp_rw [hsq]
    rw [integral_const_mul, integral_gaussian, div_one, hC₂,
      inv_mul_cancel₀ (Real.sqrt_pos.2 Real.pi_pos).ne']
  refine ⟨fun x => mul_pos hC (Real.exp_pos _), gpGaussian_deriv, hc,
    hmass, hkin, htrap, hnorm, ?_⟩
  rw [gp_linear_trap_square _ _ gpGaussian_deriv hc hmass hkin htrap, hnorm]
  simp

theorem gp_linear_trap_unique_nonnegative (f df : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x) (hdf : Continuous df)
    (hmass : Integrable (fun x => f x ^ 2))
    (hkin : Integrable (fun x => df x ^ 2))
    (htrap : Integrable (fun x => (x * f x) ^ 2))
    (hNorm : (∫ x : ℝ, f x ^ 2) = 1) (hNonneg : ∀ x, 0 ≤ f x)
    (hMin : gpLinearTrapEnergy f df = 1 / 2) :
    f = gpLinearTrapGaussian := by
  let a (x : ℝ) := df x + x * f x
  have hca : Continuous a := hdf.add (continuous_id.mul
    (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt))
  have hInt : Integrable (fun x => a x ^ 2) := by
    refine ((hkin.add htrap).const_mul 2).mono' (hca.pow 2).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change (df x + x * f x) ^ 2 ≤ 2 * (df x ^ 2 + (x * f x) ^ 2)
      nlinarith only [sq_nonneg (df x - x * f x)]
  have he := gp_linear_trap_square f df hf hdf hmass hkin htrap
  rw [hMin, hNorm] at he
  have h0 : (∫ x : ℝ, a x ^ 2) = 0 := by
    change 1 / 2 = 1 / 2 + (∫ x : ℝ, a x ^ 2) / 2 at he
    linarith
  have haeSq := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (a x)) hInt).mp h0
  have hae : a =ᵐ[volume] 0 := by
    filter_upwards [haeSq] with x hx
    exact eq_zero_of_pow_eq_zero hx
  have hAnn := (Continuous.ae_eq_iff_eq volume hca continuous_const).mp hae
  obtain ⟨hG, _, _, _, _, _, hGnorm, _⟩ := gp_linear_trap_gaussian_minimizer
  have hd (x : ℝ) : HasDerivAt (fun y => f y / gpLinearTrapGaussian y) 0 x := by
    have hdx : df x = -x * f x := by
      have h := congrFun hAnn x
      change df x + x * f x = 0 at h
      linarith
    convert (hf x).div (gpGaussian_deriv x) (hG x).ne' using 1
    rw [hdx]
    have hn : -x * f x * gpLinearTrapGaussian x - f x * (-x * gpLinearTrapGaussian x) = 0 := by ring
    rw [hn, zero_div]
  obtain ⟨c, hc⟩ := isOpen_univ.exists_is_const_of_deriv_eq_zero
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).isPreconnected
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x _ => (hd x).deriv)
  have hScale (x : ℝ) : f x = c * gpLinearTrapGaussian x :=
    (div_eq_iff (hG x).ne').mp (hc x (Set.mem_univ x))
  have hC : 0 ≤ c := by
    exact nonneg_of_mul_nonneg_left (by simpa only [← hScale] using hNonneg 0) (hG 0)
  have hC₂ : c ^ 2 = 1 := by
    rw [show c ^ 2 = c ^ 2 * (∫ x : ℝ, gpLinearTrapGaussian x ^ 2) by rw [hGnorm, mul_one],
      ← integral_const_mul]
    simpa only [hScale, mul_pow] using hNorm
  have hc₁ : c = 1 := by nlinarith [sq_nonneg (c - 1)]
  funext x
  simp [hScale x, hc₁]

end Coelestis.AMOPhysics
