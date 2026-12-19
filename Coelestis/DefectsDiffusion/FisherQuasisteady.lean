import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# DD-09 · Quasi-steady Fisher grain-boundary profile

At fixed observation time, the frozen lateral leakage approximation gives
`c'' = k² c` with positive inverse penetration length `k`. For example, in the
absence of segregation the coefficient is `k² = 2√D/(δ D_b √(πt))`.
Use a differentiable extension to the real line for the depth profile and
impose the physical conditions `c(0)=c₀` and `c → 0` at positive infinite
depth. Integrating factors diagonalize the constant-coefficient equation.
Decay eliminates the growing branch and the logarithm of the resulting
positive profile is affine in depth. The time-dependent coupled slab–bulk
diffusion equations and the accuracy of the leakage approximation are outside
this result.
-/
set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

open Filter
open scoped Topology

/-- The unique decaying classical profile with prescribed surface concentration has affine log. -/
theorem fisher_quasisteady_profile (k c₀ : ℝ) (hk : 0 < k) (hc₀ : 0 < c₀)
    (c dc : ℝ → ℝ) (hfirst : ∀ x, HasDerivAt c (dc x) x)
    (hsecond : ∀ x, HasDerivAt dc (k ^ 2 * c x) x)
    (hsurface : c 0 = c₀) (hdecay : Tendsto c atTop (𝓝 0)) :
    ∀ x, c x = c₀ * Real.exp (-k * x) ∧ Real.log (c x) = Real.log c₀ - k * x := by
  let f := fun x => (dc x + k * c x) * Real.exp (-k * x)
  let g := fun x => (dc x - k * c x) * Real.exp (k * x)
  have hfd (x : ℝ) : HasDerivAt f 0 x := by
    have harg := (hasDerivAt_id x).const_mul (-k)
    exact (((hsecond x).add ((hfirst x).const_mul k)).mul harg.exp).congr_deriv (by
      simp only [Pi.add_apply, id_eq]
      ring)
  have hgd (x : ℝ) : HasDerivAt g 0 x := by
    have harg := (hasDerivAt_id x).const_mul k
    exact (((hsecond x).sub ((hfirst x).const_mul k)).mul harg.exp).congr_deriv (by
      simp only [Pi.sub_apply, id_eq]
      ring)
  have hf (x : ℝ) : f x = dc 0 + k * c₀ := by
    have h := is_const_of_deriv_eq_zero (fun x => (hfd x).differentiableAt)
      (fun x => (hfd x).deriv) x 0
    simpa [f, hsurface] using h
  have hg (x : ℝ) : g x = dc 0 - k * c₀ := by
    have h := is_const_of_deriv_eq_zero (fun x => (hgd x).differentiableAt)
      (fun x => (hgd x).deriv) x 0
    simpa [g, hsurface] using h
  have hneg (x : ℝ) : Real.exp (-k * x) = (Real.exp (k * x))⁻¹ := by
    rw [neg_mul, Real.exp_neg]
  have heq (x : ℝ) : 2 * k * c x =
      (dc 0 + k * c₀) * Real.exp (k * x) - (dc 0 - k * c₀) * Real.exp (-k * x) := by
    have hx := hf x
    have hy := hg x
    dsimp [f] at hx
    dsimp [g] at hy
    rw [hneg] at hx
    rw [hneg, ← div_eq_mul_inv]
    rw [← div_eq_mul_inv] at hx
    rw [div_eq_iff (Real.exp_ne_zero _)] at hx
    rw [← hy, mul_div_cancel_right₀ _ (Real.exp_ne_zero _), ← hx]
    ring
  have hexp : Tendsto (fun x => Real.exp (-k * x)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)
  have hconstant (x : ℝ) : (2 * k * c x + (dc 0 - k * c₀) * Real.exp (-k * x)) *
      Real.exp (-k * x) = dc 0 + k * c₀ := by
    rw [heq, sub_add_cancel, hneg, mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
  have ha : dc 0 + k * c₀ = 0 := by
    have hlim := ((hdecay.const_mul (2 * k)).add (hexp.const_mul (dc 0 - k * c₀))).mul hexp
    have hlim' : Tendsto (fun _ : ℝ => dc 0 + k * c₀) atTop (𝓝 0) := by
      simpa only [hconstant, mul_zero, add_zero] using hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim'
  have hdc : dc 0 = -k * c₀ := by linarith
  intro x
  have hx := heq x
  rw [ha, hdc, zero_mul, zero_sub] at hx
  have hcx : c x = c₀ * Real.exp (-k * x) := by
    apply (mul_left_cancel₀ (show 2 * k ≠ 0 by positivity))
    linear_combination hx
  refine ⟨hcx, ?_⟩
  rw [hcx, Real.log_mul hc₀.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

end Coelestis.DefectsDiffusion
