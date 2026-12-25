import Coelestis.QuantumFieldTheory.GellMannLowVariableGapIncoming

/-! QF-125 · Joint witness and known answer for the variable-gap two-band adiabatic estimate.

`A = ℂ × ℂ` with the rank-one band projection `P = (1, 0)`, lower band `a = 0`, nonconstant gap
`g(t) = 2 + sin t` (so `δ = 1`, `|g'| ≤ 1 = M`), `ε = 1` and `D = 0`. Then
`H(t) = (0, g(t))`, and with `G(t) = 2t - cos t + 1` (`G' = g`, `G(0) = 0`) the evolutions are
`U(t) = (1, exp(-i G(t)))` and `Y(t) = (1, exp(i G(t)))`. The projection is genuine
(`P² = P = P*`, neither `0` nor `1`) and the gap varies, so every hypothesis holds with a
nontrivial two-band Hamiltonian. The theorem's own bound forces the known answer `L = 1` and
zero leakage. A moving projection is not witnessed here: its Schrödinger evolution has no
closed form. -/

open Filter Set Complex Coelestis.QuantumFieldTheory
open scoped Topology

namespace GellMannLowVariableGapWitness

noncomputable def G (t : ℝ) : ℝ := 2 * t - Real.cos t + 1
noncomputable def gap (t : ℝ) : ℝ := 2 + Real.sin t
def P : ℂ × ℂ := (1, 0)
noncomputable def U (t : ℝ) : ℂ × ℂ := (1, cexp (-(I * (G t : ℂ))))
noncomputable def Y (t : ℝ) : ℂ × ℂ := (1, cexp (I * (G t : ℂ)))

lemma hasDerivAt_G (t : ℝ) : HasDerivAt G (gap t) t := by
  have h : HasDerivAt (fun x => 2 * x - Real.cos x + 1) (2 * 1 - -Real.sin t) t :=
    (((hasDerivAt_id t).const_mul (2 : ℝ)).sub (Real.hasDerivAt_cos t)).add_const 1
  exact h.congr_deriv (by simp [gap])

lemma hasDerivAt_U (t : ℝ) :
    HasDerivAt U ((0 : ℂ), -(I * (gap t : ℂ)) * cexp (-(I * (G t : ℂ)))) t := by
  refine (hasDerivAt_const t (1 : ℂ)).prodMk ?_
  convert ((hasDerivAt_G t).ofReal_comp.const_mul I).neg.cexp using 1
  simp only [Pi.neg_apply]
  ring

lemma hasDerivAt_Y (t : ℝ) :
    HasDerivAt Y ((0 : ℂ), I * (gap t : ℂ) * cexp (I * (G t : ℂ))) t := by
  refine (hasDerivAt_const t (1 : ℂ)).prodMk ?_
  convert ((hasDerivAt_G t).ofReal_comp.const_mul I).cexp using 1
  ring

lemma isStarProjection_P : IsStarProjection P :=
  ⟨show P * P = P by ext <;> simp [P], show star P = P by ext <;> simp [P]⟩

/-- `P` is a genuine band projection: neither `0` nor `1`. -/
example : P ≠ 0 ∧ P ≠ 1 :=
  ⟨by simp [P, Prod.ext_iff], by simp [P, Prod.ext_iff]⟩

/-- The hypotheses hold jointly with a nonconstant gap; the conclusions give zero leakage and the
known limit `1`. -/
example : (∀ t ∈ Ici (0 : ℝ), U t ∈ unitary (ℂ × ℂ) ∧ (1 - P) * U t * P = 0) ∧
    ∃ L : ℂ × ℂ, Tendsto (fun t => Y t * U t) atTop (𝓝 L) ∧ L = 1 := by
  obtain ⟨hall, L, hL, hb⟩ := gellMannLow_variableGap_adiabatic (A := ℂ × ℂ) U Y (fun _ => P)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) gap Real.cos 1 1 0 1 one_pos one_pos
    (fun _ => isStarProjection_P)
    (fun t => by simp only [gap]; linarith [Real.neg_one_le_sin t])
    (fun t => (Real.hasDerivAt_sin t).const_add 2) Real.continuous_cos Real.abs_cos_le_one
    (fun t => hasDerivAt_const t P) (fun t => hasDerivAt_const t 0) continuous_const
    (fun t _ => by simp) (fun t _ => by simp)
    (by simp [U, G]) (by simp [Y, G])
    (fun t _ => (hasDerivAt_U t).congr_deriv (by
      ext <;> simp [P, U, Complex.real_smul] <;> ring))
    (fun t _ => (hasDerivAt_Y t).congr_deriv (by
      ext <;> simp [P, Y, Complex.real_smul] <;> ring))
  refine ⟨fun t ht => ⟨(hall t ht).1, ?_⟩, L, hL, ?_⟩
  · have h := (hall t ht).2.2.2
    simpa using h
  · have h : ‖L - 1‖ ≤ 0 := by simpa using hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

end GellMannLowVariableGapWitness
