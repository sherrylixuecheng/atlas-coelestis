import Coelestis.QuantumFieldTheory.GellMannLowVariableGapIncoming

/-! QF-31 · A stationary projection in a two-band system. -/

open Filter Coelestis.QuantumFieldTheory
open scoped Topology

example : ∃ L : ℝ, Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 L) ∧ ‖L - 1‖ ≤ 0 := by
  simpa using gellMannLow_variableGap_incoming (B := ℝ)
    (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 2) (fun _ => 0) 1 1 1 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun t => hasDerivAt_const t (2 : ℝ)) continuous_const (by simp)
    (by simp) (by simp) (by simp)
    (fun t => hasDerivAt_const t (1 : ℝ)) (fun t => hasDerivAt_const t (0 : ℝ))
    continuous_const (by simp) (by simp) (by norm_num)
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ))
    (fun t _ => by simpa using hasDerivAt_const t (1 : ℝ))

/-! Variable gap in `B = ℂ`: gap `g(t) = 2 + sin t` (so `δ = 1`, `|g'| ≤ 1 = M`), lower band
`a = -g/2`, stationary non-real `P = (1 + i)/2` (`‖P‖ ≤ 1`, `D = 0`) and `ε = 1`. Then
`H = a P + (a + g)(1 - P) = -i g/2`, so `U = exp(-i G/2)` and `Y = exp(i G/2)` with
`G(t) = 2t - cos t`. A moving projection is tested in `GellMannLowTwoBandIncoming`. -/

namespace GellMannLowVariableGapWitness

open Complex Set

noncomputable def G (t : ℝ) : ℝ := 2 * t - Real.cos t
noncomputable def P : ℂ := (1 + I) / 2
noncomputable def U (t : ℝ) : ℂ := cexp (-(I / 2) * (G t : ℂ))
noncomputable def Y (t : ℝ) : ℂ := cexp (I / 2 * (G t : ℂ))

lemma hasDerivAt_G (t : ℝ) : HasDerivAt G (2 + Real.sin t) t := by
  have h : HasDerivAt (fun x => 2 * x - Real.cos x) (2 * 1 - -Real.sin t) t :=
    ((hasDerivAt_id t).const_mul (2 : ℝ)).sub (Real.hasDerivAt_cos t)
  exact h.congr_deriv (by ring)

lemma hasDerivAt_U (t : ℝ) :
    HasDerivAt U (-(I / 2) * ((2 + Real.sin t : ℝ) : ℂ) * U t) t := by
  unfold U
  convert ((hasDerivAt_G t).ofReal_comp.const_mul (-(I / 2))).cexp using 1
  ring

lemma hasDerivAt_Y (t : ℝ) : HasDerivAt Y (I / 2 * ((2 + Real.sin t : ℝ) : ℂ) * Y t) t := by
  unfold Y
  convert ((hasDerivAt_G t).ofReal_comp.const_mul (I / 2)).cexp using 1
  ring

lemma norm_P : ‖P‖ ≤ 1 := by
  have h : ‖1 + I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  rw [P, norm_div, show ‖(2 : ℂ)‖ = 2 by simp, div_le_one two_pos]
  exact h

lemma YU (t : ℝ) : Y t * U t = 1 := by
  rw [Y, U, ← Complex.exp_add,
    show I / 2 * (G t : ℂ) + -(I / 2) * (G t : ℂ) = 0 by ring, Complex.exp_zero]

/-- The theorem applies with a non-constant gap, and its limit is the known answer `1`. Here
`Y U` is constant, so the example witnesses the hypotheses; the error bound is not evaluated. -/
example : ∃ L : ℂ, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧ L = 1 := by
  obtain ⟨L, hL, -⟩ := gellMannLow_variableGap_incoming (B := ℂ) U Y (fun _ => P)
    (fun _ => 0) (fun _ => 0) (fun t => -(2 + Real.sin t) / 2) (fun t => 2 + Real.sin t)
    Real.cos 1 1 1 0 1 one_pos one_pos zero_le_one le_rfl zero_le_one
    (fun t => by linarith [Real.neg_one_le_sin t])
    (fun t => (Real.hasDerivAt_sin t).const_add 2) Real.continuous_cos Real.abs_cos_le_one
    (fun t => by rw [U, Complex.norm_exp]; simp)
    (fun t => by rw [Y, Complex.norm_exp]; simp)
    (fun _ => norm_P) (fun t => hasDerivAt_const t P) (fun t => hasDerivAt_const t 0)
    continuous_const (fun t _ => by simp) (fun t _ => by simp) (YU 0)
    (fun t _ => (hasDerivAt_U t).congr_deriv (by
      simp only [P, inv_one, one_smul, Complex.real_smul]
      push_cast
      ring))
    (fun t _ => (hasDerivAt_Y t).congr_deriv (by
      simp only [P, inv_one, one_smul, Complex.real_smul, zero_mul, mul_zero, sub_zero,
        add_zero]
      push_cast
      ring))
  refine ⟨L, hL, tendsto_nhds_unique hL ?_⟩
  simp only [YU]
  exact tendsto_const_nhds

end GellMannLowVariableGapWitness
