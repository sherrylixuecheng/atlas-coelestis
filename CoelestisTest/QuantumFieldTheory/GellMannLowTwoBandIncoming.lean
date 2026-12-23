import Coelestis.QuantumFieldTheory.GellMannLowTwoBandIncoming

/-! QF-31 · A constant path in the lower band satisfies the incoming estimates. -/

open Filter Coelestis.QuantumFieldTheory
open scoped Topology

example : ∃ L : ℝ, Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 L) ∧ ‖L - 1‖ ≤ 0 := by
  simpa using gellMannLow_twoBand_incoming (B := ℝ)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    0 2 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by simp) (by simp) (by simp)
    (fun t => hasDerivAt_const t (1 : ℝ)) (fun t => hasDerivAt_const t (0 : ℝ))
    continuous_const (by simp) (by simp) (by norm_num)
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ))
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ))

/-! Non-degenerate instance in `B = ℂ` with bands `a = -1`, `b = 1`, `ε = 1`.
In a real scalar algebra the bounds `‖U‖, ‖Y‖ ≤ 1` force a vanishing generator, so the
witness uses a purely imaginary one. The moving "projection" is
`P(t) = 1/2 + i w(t)` with the bounded sigmoid `w(t) = (1 + e^t)⁻¹`, so
`H = -P + (1 - P) = -2 i w`. The evolutions are the phases `U = exp(-2 i W)` and
`Y = exp(2 i W)` with `W(t) = t - log(1 + e^t)`, `W' = w`. On `t ≥ 0` the derivatives
`|w'| = e^t/(1+e^t)²` and `|w''| = e^t |e^t - 1|/(1+e^t)³` are at most `e^{-t}` (`D = 1`),
and `‖P‖ ≤ 2`. Known answer: `Y t · U t = 1`, so the limit is `1`. -/

namespace GellMannLowTwoBandWitness

open Complex MeasureTheory Set

noncomputable def w (t : ℝ) : ℝ := (1 + Real.exp t)⁻¹
noncomputable def w₁ (t : ℝ) : ℝ := -Real.exp t / (1 + Real.exp t) ^ 2
noncomputable def w₂ (t : ℝ) : ℝ := Real.exp t * (Real.exp t - 1) / (1 + Real.exp t) ^ 3
noncomputable def W (t : ℝ) : ℝ := t - Real.log (1 + Real.exp t)

noncomputable def P (t : ℝ) : ℂ := 1 / 2 + I * (w t : ℂ)
noncomputable def dP (t : ℝ) : ℂ := I * (w₁ t : ℂ)
noncomputable def ddP (t : ℝ) : ℂ := I * (w₂ t : ℂ)
noncomputable def U (t : ℝ) : ℂ := cexp (-2 * I * (W t : ℂ))
noncomputable def Y (t : ℝ) : ℂ := cexp (2 * I * (W t : ℂ))

lemma pos (t : ℝ) : 0 < 1 + Real.exp t := by positivity

lemma hasDerivAt_w (t : ℝ) : HasDerivAt w (w₁ t) t := by
  unfold w
  have h := ((Real.hasDerivAt_exp t).const_add 1).inv (pos t).ne'
  exact h

lemma hasDerivAt_w₁ (t : ℝ) : HasDerivAt w₁ (w₂ t) t := by
  unfold w₁
  have h := (Real.hasDerivAt_exp t).neg.div (((Real.hasDerivAt_exp t).const_add 1).pow 2)
    (pow_ne_zero 2 (pos t).ne')
  refine h.congr_deriv ?_
  have := (pos t).ne'
  simp only [w₂, Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

lemma hasDerivAt_W (t : ℝ) : HasDerivAt W (w t) t := by
  unfold W
  have h := (hasDerivAt_id' t).sub (((Real.hasDerivAt_exp t).const_add 1).log (pos t).ne')
  refine h.congr_deriv ?_
  have := (pos t).ne'
  simp only [w]
  field_simp
  ring

lemma hasDerivAt_U (t : ℝ) : HasDerivAt U (-2 * I * (w t : ℂ) * U t) t := by
  unfold U
  have h := ((hasDerivAt_W t).ofReal_comp.const_mul (-2 * I)).cexp
  convert h using 1
  ring

lemma hasDerivAt_Y (t : ℝ) : HasDerivAt Y (2 * I * (w t : ℂ) * Y t) t := by
  unfold Y
  have h := ((hasDerivAt_W t).ofReal_comp.const_mul (2 * I)).cexp
  convert h using 1
  ring

lemma hasDerivAt_P (t : ℝ) : HasDerivAt P (dP t) t := by
  unfold P
  simpa [dP] using ((hasDerivAt_w t).ofReal_comp.const_mul I).const_add (1 / 2 : ℂ)

lemma hasDerivAt_dP (t : ℝ) : HasDerivAt dP (ddP t) t := by
  unfold dP
  simpa [ddP] using (hasDerivAt_w₁ t).ofReal_comp.const_mul I

lemma norm_phase (r : ℝ) (c : ℝ) : ‖cexp (c * I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

lemma norm_I_mul (r : ℝ) : ‖I * (r : ℂ)‖ = |r| := by
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma w_bounds (t : ℝ) : 0 < w t ∧ w t ≤ 1 :=
  ⟨inv_pos.mpr (pos t), inv_le_one_of_one_le₀ (by linarith [Real.exp_pos t])⟩

lemma norm_P (t : ℝ) : ‖P t‖ ≤ 2 := by
  have hw := w_bounds t
  calc ‖P t‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖I * (w t : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 := by
      rw [norm_I_mul, abs_of_pos hw.1]
      norm_num
      linarith

lemma bound_w₁ (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖dP t‖ ≤ 1 * Real.exp (-t) := by
  have hx : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h0 : 0 < Real.exp t := Real.exp_pos t
  rw [dP, norm_I_mul, w₁, one_mul, Real.exp_neg, abs_div, abs_neg, abs_of_pos h0,
    abs_of_pos (by positivity), div_le_iff₀ (by positivity), inv_mul_eq_div,
    le_div_iff₀ h0]
  nlinarith

lemma bound_w₂ (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) : ‖ddP t‖ ≤ 1 * Real.exp (-t) := by
  have hx : 1 ≤ Real.exp t := Real.one_le_exp ht
  have h0 : 0 < Real.exp t := Real.exp_pos t
  rw [ddP, norm_I_mul, w₂, one_mul, Real.exp_neg, abs_div,
    abs_of_nonneg (by nlinarith), abs_of_pos (by positivity), div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ h0]
  nlinarith [sq_nonneg (Real.exp t)]

lemma continuous_ddP : Continuous ddP := by
  have h : Continuous w₂ := by
    show Continuous fun t => Real.exp t * (Real.exp t - 1) / (1 + Real.exp t) ^ 3
    exact (by fun_prop : Continuous fun t => Real.exp t * (Real.exp t - 1)).div
      (by fun_prop : Continuous fun t => (1 + Real.exp t) ^ 3) (fun t => (pow_pos (pos t) 3).ne')
  exact continuous_const.mul (Complex.continuous_ofReal.comp h)

lemma start : Y 0 * U 0 = 1 := by
  rw [Y, U, ← Complex.exp_add,
    show 2 * I * (W 0 : ℂ) + -2 * I * (W 0 : ℂ) = 0 by ring, Complex.exp_zero]

lemma YU (t : ℝ) : Y t * U t = 1 := by
  rw [Y, U, ← Complex.exp_add,
    show 2 * I * (W t : ℂ) + -2 * I * (W t : ℂ) = 0 by ring, Complex.exp_zero]

/-- The theorem applies to this instance and its limit is the known answer `1`. Here `Y U` is
constant, so the example witnesses the hypotheses; the error bound is not evaluated. -/
example : ∃ L : ℂ, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧ L = 1 := by
  obtain ⟨L, hL, -⟩ := gellMannLow_twoBand_incoming (B := ℂ) U Y P dP ddP (-1) 1 1 2 1
    (by norm_num) one_pos (by norm_num) zero_le_one
    (fun t => by simpa [U] using (norm_phase (W t) (-2)).le)
    (fun t => by simpa [Y] using (norm_phase (W t) 2).le)
    norm_P hasDerivAt_P hasDerivAt_dP continuous_ddP bound_w₁ bound_w₂ start
    (fun t _ => (hasDerivAt_U t).congr_deriv (by
      simp only [P, inv_one, one_smul, neg_smul]
      ring))
    (fun t _ => (hasDerivAt_Y t).congr_deriv (by
      simp only [P, dP, inv_one, one_smul, neg_smul]
      ring))
  refine ⟨L, hL, tendsto_nhds_unique hL ?_⟩
  simp only [YU]
  exact tendsto_const_nhds

end GellMannLowTwoBandWitness
