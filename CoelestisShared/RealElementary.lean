import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Elementary one-variable real facts

Small real-variable lemmas used by several directions: the derivative of the squared negative
part `x ↦ (min x 0)²`, which is differentiable everywhere including the kink at `0`, and strict
monotonicity of `a ↦ a / (N + a)` for `N > 0`. Each previously appeared as a private copy in
more than one proof module.
-/

set_option autoImplicit false

namespace CoelestisShared.RealElementary

open Set Filter Topology

/-- Real and imaginary parts of the negative complex phase. -/
theorem phase_re (x : ℝ) : (Complex.exp (-(x : ℂ) * Complex.I)).re = Real.cos x := by
  rw [show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

theorem phase_im (x : ℝ) : (Complex.exp (-(x : ℂ) * Complex.I)).im = -Real.sin x := by
  rw [show -(x : ℂ) * Complex.I = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]

/-- Derivative of `x ↦ min(x, 0)²` is `2 min(x, 0)`, including at the kink `x = 0`. -/
theorem hasDerivAt_min_sq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (min y 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    rw [min_eq_left hx.le]
    apply h.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [min_eq_left (le_of_lt hy)]
  · subst hx
    have h1 : HasDerivWithinAt (fun y : ℝ => (min y 0) ^ 2) 0 (Iic 0) 0 := by
      have h : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      refine h.hasDerivWithinAt.congr (fun y hy => ?_) (by simp)
      rw [min_eq_left (mem_Iic.mp hy)]
    have h2 : HasDerivWithinAt (fun y : ℝ => (min y 0) ^ 2) 0 (Ici 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr (fun y hy => ?_) (by simp)
      rw [min_eq_right (mem_Ici.mp hy)]; ring
    have h3 := h1.union h2
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h3
    simpa using h3
  · rw [min_eq_right hx.le]
    have h : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x := hasDerivAt_const x 0
    rw [show (2 : ℝ) * 0 = 0 by ring]
    apply h.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [min_eq_right (le_of_lt hy)]; ring

/-- For `N > 0`, the occupied fraction `a / (N + a)` is strictly increasing in `a > 0`. -/
theorem div_add_lt_div_add {N a b : ℝ} (hN : 0 < N) (ha : 0 < a) (hab : a < b) :
    a / (N + a) < b / (N + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The reciprocal hyperbolic cosine tends to zero at both real infinities for positive scale. -/
theorem tendsto_sech {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun t : ℝ => (Real.cosh (κ * t))⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => (Real.cosh (κ * t))⁻¹) atBot (𝓝 0) := by
  have hPos : Tendsto (fun t : ℝ => Real.exp (κ * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hκ)
  have hNeg : Tendsto (fun t : ℝ => Real.exp (-(κ * t))) atBot atTop := by
    apply Real.tendsto_exp_atTop.comp
    simpa [neg_mul] using tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr hκ)
  have hCoshTop : Tendsto (fun t : ℝ => Real.cosh (κ * t)) atTop atTop := by
    apply tendsto_atTop_mono (fun t => ?_) (hPos.atTop_div_const (by norm_num : 0 < (2 : ℝ)))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(κ * t))]
  have hCoshBot : Tendsto (fun t : ℝ => Real.cosh (κ * t)) atBot atTop := by
    apply tendsto_atTop_mono (fun t => ?_) (hNeg.atTop_div_const (by norm_num : 0 < (2 : ℝ)))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (κ * t)]
  exact ⟨tendsto_inv_atTop_zero.comp hCoshTop, tendsto_inv_atTop_zero.comp hCoshBot⟩

/-- The square of `√3`, used by elementary coordinate calculations. -/
theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- A real number whose absolute value is less than one has square less than one. -/
theorem sq_lt_one_of_abs_lt {v : ℝ} (hv : |v| < 1) : v ^ 2 < 1 := by
  have := sq_lt_sq' (abs_lt.mp hv).1 (abs_lt.mp hv).2
  simpa using this

end CoelestisShared.RealElementary
