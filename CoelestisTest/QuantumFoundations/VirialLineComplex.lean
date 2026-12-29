import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Coelestis.QuantumFoundations.VirialLineComplex

/-! # Virial theorem for a complex eigenfunction on the line: test (QM-05, `virial_line_complex`)

Witness: the purely imaginary harmonic ground state `ψ(x) = i e^{−x²/2}` of
`−½ ψ'' + (x²/2) ψ = ½ ψ` (`c = ½`, `E = ½`) satisfies all hypotheses of `virial_line_complex`,
with the real and imaginary parts entering the boundary function through `|ψ|²` and `Re(ψ̄ψ')`.
Known answer: its boundary function vanishes identically. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFoundations.VirialLineComplexTest

open MeasureTheory Coelestis.QuantumFoundations Complex

private noncomputable def u (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 2)
private noncomputable def u' (x : ℝ) : ℝ := -x * Real.exp (-x ^ 2 / 2)
private noncomputable def u'' (x : ℝ) : ℝ := (x ^ 2 - 1) * Real.exp (-x ^ 2 / 2)
private noncomputable def V₀ (x : ℝ) : ℝ := x ^ 2 / 2

private theorem hu (x : ℝ) : HasDerivAt u (u' x) x := by
  have h := (((hasDerivAt_id' x).mul (hasDerivAt_id' x)).neg.div_const 2).exp
  have hf : u = fun y => Real.exp (-(y * y) / 2) := by funext y; unfold u; rw [sq]
  have hd : u' x = Real.exp (-(x * x) / 2) * (-(1 * x + x * 1) / 2) := by unfold u'; rw [sq]; ring
  rw [hf, hd]; exact h

private theorem hu' (x : ℝ) : HasDerivAt u' (u'' x) x := by
  have h := (hasDerivAt_id' x).neg.mul (hu x)
  have hf : u' = fun y => -y * u y := by funext y; rfl
  have hd : u'' x = -1 * u x + -x * u' x := by unfold u'' u' u; ring
  rw [hf, hd]; exact h

private theorem hV₀ (x : ℝ) : HasDerivAt V₀ x x := by
  have h := ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).div_const 2
  have hf : V₀ = fun y => y * y / 2 := by funext y; unfold V₀; ring
  rw [hf]; convert h using 1; ring

private noncomputable def ψ (x : ℝ) : ℂ := (u x : ℂ) * I
private noncomputable def ψ' (x : ℝ) : ℂ := (u' x : ℂ) * I
private noncomputable def ψ'' (x : ℝ) : ℂ := (u'' x : ℂ) * I

private theorem norm_mul_I (a : ℝ) : ‖(a : ℂ) * I‖ ^ 2 = a ^ 2 := by
  rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, sq_abs]

private theorem conj_re (a b : ℝ) : (starRingEnd ℂ ((a : ℂ) * I) * ((b : ℂ) * I)).re = a * b := by
  simp [mul_re]

/-- Known answer: the boundary function of `i e^{−x²/2}` vanishes identically. -/
theorem boundary_zero (x : ℝ) :
    x * ((1 / 2 : ℝ) * ‖ψ' x‖ ^ 2 - (V₀ x - 1 / 2) * ‖ψ x‖ ^ 2) +
      (1 / 2 : ℝ) * (starRingEnd ℂ (ψ x) * ψ' x).re = 0 := by
  unfold ψ ψ'
  rw [norm_mul_I, norm_mul_I, conj_re]
  unfold u u' V₀
  ring

private theorem exp_sq (x : ℝ) : Real.exp (-x ^ 2 / 2) ^ 2 = Real.exp (-1 * x ^ 2) := by
  rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

private theorem hx2 : Integrable fun x : ℝ => x ^ 2 * Real.exp (-1 * x ^ 2) := by
  simpa using integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)

/-- Witness: all hypotheses of `virial_line_complex` hold together for `i e^{−x²/2}`. -/
example : 2 * ((1 / 2 : ℝ) * ∫ x, ‖ψ' x‖ ^ 2) = ∫ x, x * x * ‖ψ x‖ ^ 2 := by
  refine virial_line_complex (1 / 2) (1 / 2) ψ ψ' ψ'' V₀ id
    (fun x => (hu x).ofReal_comp.mul_const I) (fun x => (hu' x).ofReal_comp.mul_const I) hV₀
    (fun x => ?_) ?_ ?_ ?_
  · have h : -(1 / 2 : ℝ) * u'' x + V₀ x * u x = (1 / 2 : ℝ) * u x := by unfold u'' V₀ u; ring
    have h2 := congrArg (fun r : ℝ => (r : ℂ) * I) h
    simp only [ψ, ψ''] at h2 ⊢
    push_cast at h2 ⊢
    linear_combination h2
  · refine hx2.congr (Filter.Eventually.of_forall fun x => ?_)
    show x ^ 2 * Real.exp (-1 * x ^ 2) = ‖ψ' x‖ ^ 2
    unfold ψ'; rw [norm_mul_I]; unfold u'; rw [mul_pow, neg_sq, exp_sq]
  · refine hx2.congr (Filter.Eventually.of_forall fun x => ?_)
    show x ^ 2 * Real.exp (-1 * x ^ 2) = x * id x * ‖ψ x‖ ^ 2
    unfold ψ; rw [norm_mul_I]; unfold u; rw [exp_sq, id]; ring
  · rw [show (fun x => x * ((1 / 2 : ℝ) * ‖ψ' x‖ ^ 2 - (V₀ x - 1 / 2) * ‖ψ x‖ ^ 2) +
        (1 / 2 : ℝ) * (starRingEnd ℂ (ψ x) * ψ' x).re) = fun _ => (0 : ℝ) from funext boundary_zero]
    exact integrable_zero _ _ _

end CoelestisTest.QuantumFoundations.VirialLineComplexTest
