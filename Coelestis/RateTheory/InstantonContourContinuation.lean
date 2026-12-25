import Coelestis.RateTheory.InstantonRingPolymer
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Convex

/-!
# The rotated-contour prescription as an analytic continuation (RT-13)

Theory. At a barrier saddle the Gaussian integral in the negative-curvature direction diverges.
The Im F prescription (`rotatedSaddleIntegral`) rotates that coordinate, `y ↦ −i y`, and keeps
one half of the result. This module justifies the prescription in one dimension: the half-line
Gaussian `G(b) = ∫_0^∞ e^{−b x²} dx = ½ (π/b)^{1/2}` (`Re b > 0`) has a unique analytic
continuation to `U = {Re b > 0} ∪ {Im b > 0}`, and its boundary value at a negative curvature
`b = κ < 0`, approached from `Im b > 0` (the `+i0` prescription), is exactly the rotated
half-line integral `−i ∫_0^∞ e^{−κ (−i y)²} dy = −(i/2) √(π/|κ|)`. Approached from `Im b < 0`
it is the complex conjugate `+(i/2) √(π/|κ|)`; the choice of side fixes the sign of `Im Z`.
The factor `½` of the prescription is the half line: `½ ∫_ℝ = ∫_0^∞` for the even integrand.

Setting: `κ < 0` real; principal branch of `z^{1/2}` (Mathlib's `cpow`).

Contents.
* `cpow_half_of_im_neg`, `cpow_half_of_im_pos`: `z^{1/2} = ∓ i (−z)^{1/2}` for `Im z ≶ 0`.
* `halfGaussian`: `b ↦ ½ (π/b)^{1/2}`; `halfGaussian_eq_integral` (`Re b > 0`);
  `halfGaussian_differentiableOn` on `U`; `halfGaussian_unique_continuation` (identity theorem).
* `halfGaussian_tendsto_upper`, `halfGaussian_tendsto_lower`: the boundary values at `κ < 0`.
* `rotated_half_line_eq`, `rotated_full_line_half_eq`: the rotated integrals of the
  prescription.
* `rotated_contour_justified`: every analytic continuation of the half-line Gaussian to `U`
  has boundary value at `κ` (from `Im b > 0`) equal to the rotated half-line integral.

Not covered: the multidimensional product over eigen-directions (the positive directions are
ordinary Gaussians, `integral_gaussian_complex`); the cubic or quartic corrections that make
the barrier integral itself, not only its Gaussian approximation, analytic in the deformation.

Catalogue id: RT-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory Set Complex
open scoped Real

namespace Coelestis.RateTheory

/-- Branch identity: `z^{1/2} = −i (−z)^{1/2}` when `Im z < 0`. -/
theorem cpow_half_of_im_neg (z : ℂ) (hz : z.im < 0) :
    z ^ (1 / 2 : ℂ) = -I * (-z) ^ (1 / 2 : ℂ) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hnz0 : -z ≠ 0 := neg_ne_zero.2 hz0
  have hLog : Complex.log (-z) = Complex.log z + π * I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, arg_neg_eq_arg_add_pi_of_im_neg hz]
  rw [cpow_def_of_ne_zero hz0, cpow_def_of_ne_zero hnz0, hLog,
    show (Complex.log z + π * I) * (1 / 2) = Complex.log z * (1 / 2) + π / 2 * I by ring,
    Complex.exp_add, exp_pi_div_two_mul_I]
  ring_nf
  rw [I_sq]
  ring

/-- Branch identity: `z^{1/2} = i (−z)^{1/2}` when `Im z > 0`. -/
theorem cpow_half_of_im_pos (z : ℂ) (hz : 0 < z.im) :
    z ^ (1 / 2 : ℂ) = I * (-z) ^ (1 / 2 : ℂ) := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hnz0 : -z ≠ 0 := neg_ne_zero.2 hz0
  have hLog : Complex.log (-z) = Complex.log z - π * I := by
    apply Complex.ext
    · simp [Complex.log_re]
    · simp [Complex.log_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]
  rw [cpow_def_of_ne_zero hz0, cpow_def_of_ne_zero hnz0, hLog,
    show (Complex.log z - π * I) * (1 / 2) = Complex.log z * (1 / 2) + (-π / 2) * I by ring,
    Complex.exp_add, exp_neg_pi_div_two_mul_I]
  ring_nf
  rw [I_sq]
  ring

/-- The half-line Gaussian as a function of the curvature: `½ (π/b)^{1/2}`. -/
noncomputable def halfGaussian (b : ℂ) : ℂ := (π / b) ^ (1 / 2 : ℂ) / 2

/-- For `Re b > 0` it is the half-line Gaussian integral. -/
theorem halfGaussian_eq_integral (b : ℂ) (hb : 0 < b.re) :
    ∫ x : ℝ in Ioi 0, cexp (-b * (x : ℂ) ^ 2) = halfGaussian b := by
  exact integral_gaussian_complex_Ioi hb

/-- The continuation domain `{Re b > 0} ∪ {Im b > 0}`. -/
def continuationDomain : Set ℂ := {b | 0 < b.re} ∪ {b | 0 < b.im}

theorem div_mem_slitPlane (b : ℂ) (hb : b ∈ continuationDomain) : (π : ℂ) / b ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hb with hb | hb
  · left
    simp only [mem_ofPred_eq] at hb
    rw [div_re]
    have hn : 0 < normSq b := normSq_pos.2 fun h => by rw [h] at hb; simp at hb
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos Real.pi_pos hb) hn
  · right
    simp only [mem_ofPred_eq] at hb
    rw [div_im]
    have hn : 0 < normSq b := normSq_pos.2 fun h => by rw [h] at hb; simp at hb
    simp only [ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub]
    exact (neg_neg_of_pos (div_pos (mul_pos Real.pi_pos hb) hn)).ne

theorem continuationDomain_ne_zero (b : ℂ) (hb : b ∈ continuationDomain) : b ≠ 0 := by
  rintro rfl
  rcases hb with hb | hb <;> simp at hb

/-- The continuation is holomorphic on `U`. -/
theorem halfGaussian_differentiableOn : DifferentiableOn ℂ halfGaussian continuationDomain := by
  intro b hb
  apply DifferentiableAt.differentiableWithinAt
  unfold halfGaussian
  refine DifferentiableAt.div_const ?_ _
  exact ((differentiableAt_const _).div differentiableAt_id
    (continuationDomain_ne_zero b hb)).cpow_const (div_mem_slitPlane b hb)

theorem continuationDomain_isOpen : IsOpen continuationDomain := by
  exact (isOpen_lt continuous_const continuous_re).union
    (isOpen_lt continuous_const continuous_im)

theorem continuationDomain_isPreconnected : IsPreconnected continuationDomain := by
  refine IsPreconnected.union (1 + I) (by simp [mem_ofPred_eq]) (by simp [mem_ofPred_eq])
    (convex_halfSpace_re_gt 0).isPreconnected (convex_halfSpace_im_gt 0).isPreconnected

/-- **Uniqueness of the continuation.** A function holomorphic on `U` that equals the half-line
Gaussian integral for `Re b > 0` is `halfGaussian` on all of `U`. -/
theorem halfGaussian_unique_continuation (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G continuationDomain)
    (hEq : ∀ b : ℂ, 0 < b.re → G b = ∫ x : ℝ in Ioi 0, cexp (-b * (x : ℂ) ^ 2)) :
    EqOn G halfGaussian continuationDomain := by
  have hGa := hG.analyticOnNhd continuationDomain_isOpen
  have hFa := halfGaussian_differentiableOn.analyticOnNhd continuationDomain_isOpen
  refine hGa.eqOn_of_preconnected_of_eventuallyEq hFa continuationDomain_isPreconnected
    (z₀ := 1) (Or.inl (by simp)) ?_
  have hOpen : IsOpen {b : ℂ | 0 < b.re} := isOpen_lt continuous_const continuous_re
  filter_upwards [hOpen.mem_nhds (show (0 : ℝ) < (1 : ℂ).re by simp)] with b hb
  rw [hEq b hb, halfGaussian_eq_integral b hb]

/-- The boundary value at `κ < 0` from the upper half-plane: `−(i/2) √(π/|κ|)`. -/
theorem halfGaussian_tendsto_upper (κ : ℝ) (hκ : κ < 0) :
    Tendsto halfGaussian (𝓝[{b : ℂ | 0 < b.im}] (κ : ℂ))
      (𝓝 (-I * (Real.sqrt (π / -κ) : ℂ) / 2)) := by
  have hEv : (fun b : ℂ => -I * ((π : ℂ) / -b) ^ (1 / 2 : ℂ) / 2) =ᶠ[𝓝[{b : ℂ | 0 < b.im}] (κ : ℂ)]
      halfGaussian := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    change 0 < b.im at hb
    have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
    have hIm : ((π : ℂ) / b).im < 0 := by
      rw [div_im]
      have hn : 0 < normSq b := normSq_pos.2 hb0
      simp only [ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub]
      exact neg_neg_of_pos (div_pos (mul_pos Real.pi_pos hb) hn)
    unfold halfGaussian
    rw [cpow_half_of_im_neg _ hIm, div_neg]
  have hLim : ((π : ℂ) / -(κ : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (π / -κ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (div_nonneg Real.pi_pos.le (by linarith))]
    push_cast
    ring_nf
  have hSlit : (π : ℂ) / -(κ : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    rw [show (π : ℂ) / -(κ : ℂ) = ((π / -κ : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    exact div_pos Real.pi_pos (by linarith)
  have hCont : ContinuousAt (fun b : ℂ => -I * ((π : ℂ) / -b) ^ (1 / 2 : ℂ) / 2) (κ : ℂ) := by
    have hκ0 : -(κ : ℂ) ≠ 0 := by
      rw [neg_ne_zero, ofReal_ne_zero]; exact hκ.ne
    have h1 : ContinuousAt (fun b : ℂ => (π : ℂ) / -b) (κ : ℂ) :=
      continuousAt_const.div continuousAt_id.neg hκ0
    have h2 : ContinuousAt (fun b : ℂ => ((π : ℂ) / -b) ^ (1 / 2 : ℂ)) (κ : ℂ) :=
      ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ)) (x := (κ : ℂ))
        (continuousAt_cpow_const hSlit) h1
    exact (continuousAt_const.mul h2).div_const 2
  have hT := hCont.tendsto.mono_left (nhdsWithin_le_nhds (s := {b : ℂ | 0 < b.im}))
  rw [hLim] at hT
  exact hT.congr' hEv

/-- The boundary value at `κ < 0` from the lower half-plane: `+(i/2) √(π/|κ|)`. -/
theorem halfGaussian_tendsto_lower (κ : ℝ) (hκ : κ < 0) :
    Tendsto halfGaussian (𝓝[{b : ℂ | b.im < 0}] (κ : ℂ))
      (𝓝 (I * (Real.sqrt (π / -κ) : ℂ) / 2)) := by
  have hEv : (fun b : ℂ => I * ((π : ℂ) / -b) ^ (1 / 2 : ℂ) / 2) =ᶠ[𝓝[{b : ℂ | b.im < 0}] (κ : ℂ)]
      halfGaussian := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    change b.im < 0 at hb
    have hb0 : b ≠ 0 := fun h => by rw [h] at hb; simp at hb
    have hIm : 0 < ((π : ℂ) / b).im := by
      rw [div_im]
      have hn : 0 < normSq b := normSq_pos.2 hb0
      simp only [ofReal_re, ofReal_im, zero_mul, zero_div, zero_sub]
      rw [neg_pos]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg Real.pi_pos hb) hn
    unfold halfGaussian
    rw [cpow_half_of_im_pos _ hIm, div_neg]
  have hLim : ((π : ℂ) / -(κ : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (π / -κ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (div_nonneg Real.pi_pos.le (by linarith))]
    push_cast
    ring_nf
  have hSlit : (π : ℂ) / -(κ : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    left
    rw [show (π : ℂ) / -(κ : ℂ) = ((π / -κ : ℝ) : ℂ) by push_cast; ring, ofReal_re]
    exact div_pos Real.pi_pos (by linarith)
  have hCont : ContinuousAt (fun b : ℂ => I * ((π : ℂ) / -b) ^ (1 / 2 : ℂ) / 2) (κ : ℂ) := by
    have hκ0 : -(κ : ℂ) ≠ 0 := by
      rw [neg_ne_zero, ofReal_ne_zero]; exact hκ.ne
    have h1 : ContinuousAt (fun b : ℂ => (π : ℂ) / -b) (κ : ℂ) :=
      continuousAt_const.div continuousAt_id.neg hκ0
    have h2 : ContinuousAt (fun b : ℂ => ((π : ℂ) / -b) ^ (1 / 2 : ℂ)) (κ : ℂ) :=
      ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ)) (x := (κ : ℂ))
        (continuousAt_cpow_const hSlit) h1
    exact (continuousAt_const.mul h2).div_const 2
  have hT := hCont.tendsto.mono_left (nhdsWithin_le_nhds (s := {b : ℂ | b.im < 0}))
  rw [hLim] at hT
  exact hT.congr' hEv

/-- The rotated half-line integral of the prescription at `κ < 0`:
`r ∫_0^∞ e^{−κ (r y)²} dy = −(i/2) √(π/|κ|)` with `r = rotationFactor κ = −i`. -/
theorem rotated_half_line_eq (κ : ℝ) (hκ : κ < 0) :
    rotationFactor κ * ∫ y : ℝ in Ioi 0, cexp (-(κ : ℂ) * (rotationFactor κ * y) ^ 2) =
      -I * (Real.sqrt (π / -κ) : ℂ) / 2 := by
  have hr : rotationFactor κ = -I := by simp [rotationFactor, hκ]
  have hIntegrand : ∀ y : ℝ, cexp (-(κ : ℂ) * (rotationFactor κ * y) ^ 2) =
      cexp (-((-κ : ℝ) : ℂ) * (y : ℂ) ^ 2) := by
    intro y
    rw [hr]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  simp_rw [hIntegrand]
  rw [integral_gaussian_complex_Ioi (by simp; linarith), hr]
  have hLim : ((π : ℂ) / ((-κ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (π / -κ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (div_nonneg Real.pi_pos.le (by linarith))]
    push_cast
    ring_nf
  rw [hLim]
  ring

/-- The prescription's form: one half of the rotated full-line integral equals the rotated
half-line integral. -/
theorem rotated_full_line_half_eq (κ : ℝ) (hκ : κ < 0) :
    (1 / 2 : ℂ) * (rotationFactor κ * ∫ y : ℝ, cexp (-(κ : ℂ) * (rotationFactor κ * y) ^ 2)) =
      -I * (Real.sqrt (π / -κ) : ℂ) / 2 := by
  have hr : rotationFactor κ = -I := by simp [rotationFactor, hκ]
  have hIntegrand : ∀ y : ℝ, cexp (-(κ : ℂ) * (rotationFactor κ * y) ^ 2) =
      cexp (-((-κ : ℝ) : ℂ) * (y : ℂ) ^ 2) := by
    intro y
    rw [hr]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  simp_rw [hIntegrand]
  rw [integral_gaussian_complex (by simp; linarith), hr]
  have hLim : ((π : ℂ) / ((-κ : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (π / -κ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (div_nonneg Real.pi_pos.le (by linarith))]
    push_cast
    ring_nf
  rw [hLim]
  ring

/-- **Justification of the rotated-contour prescription (one direction).** Let `G` be any
holomorphic function on `U = {Re b > 0} ∪ {Im b > 0}` that equals the half-line Gaussian
`∫_0^∞ e^{−b x²} dx` for `Re b > 0`. At a negative curvature `κ < 0` its boundary value from
`Im b > 0` exists and equals the prescription's rotated integral
`½ r ∫_ℝ e^{−κ (r y)²} dy`, `r = −i`. -/
theorem rotated_contour_justified (κ : ℝ) (hκ : κ < 0) (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G continuationDomain)
    (hEq : ∀ b : ℂ, 0 < b.re → G b = ∫ x : ℝ in Ioi 0, cexp (-b * (x : ℂ) ^ 2)) :
    Tendsto G (𝓝[{b : ℂ | 0 < b.im}] (κ : ℂ))
      (𝓝 ((1 / 2 : ℂ) *
        (rotationFactor κ * ∫ y : ℝ, cexp (-(κ : ℂ) * (rotationFactor κ * y) ^ 2)))) := by
  rw [rotated_full_line_half_eq κ hκ]
  have hEqOn := halfGaussian_unique_continuation G hG hEq
  refine (halfGaussian_tendsto_upper κ hκ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (hEqOn (Or.inr hb)).symm

end Coelestis.RateTheory
