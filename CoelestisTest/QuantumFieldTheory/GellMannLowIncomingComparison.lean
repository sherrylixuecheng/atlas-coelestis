import Coelestis.QuantumFieldTheory.GellMannLowIncomingComparison

/-! QF-31 · The stationary identity evolution has zero incoming comparison error. -/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example : ∃ L : ℝ, Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 L) ∧ ‖L - 1‖ ≤ 0 := by
  let U : ℝ → ℝ := fun _ => 1
  let V : ℝ → ℝ := fun _ => 0
  have hU (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) : HasDerivAt U ((1⁻¹ : ℝ) • V t * U t) t := by
    simpa [U, V] using hasDerivAt_const t (1 : ℝ)
  have hY (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) :
      HasDerivAt U (-(U t * ((1⁻¹ : ℝ) • V t + V t))) t := by
    simpa [U, V] using hasDerivAt_const t (1 : ℝ)
  have hX (t : ℝ) (_ : t ∈ Ici (0 : ℝ)) : HasDerivAt V (V t) t := hasDerivAt_const t 0
  have h := gellMannLow_incoming_comparison U U V V V V 1 (by norm_num)
    hU hY hX (by simp [V]) (by simp [U]) (by simp [U, V])
    (by simpa [U, V] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)))
  simpa [U, V] using h

/-! Non-degenerate instance in `B = ℝ` with `ε = 1`: the decaying interaction `H(t) = e^{-t}`
drives the propagator `U(t) = exp(1 - e^{-t})` and its inverse comparison
`Y(t) = exp(e^{-t} - 1)`; the commutator primitive is `X(t) = e^{-t}` with `K = 0`
(the algebra is commutative). Known answer: `Y t · U t = 1`, so the limit is `L = 1`.
In a commutative algebra `Y U` is always constant, so this instance witnesses the
hypotheses only; non-trivial comparison errors need non-commuting generators. -/

private noncomputable abbrev gmlU (t : ℝ) : ℝ := Real.exp (1 - Real.exp (-t))
private noncomputable abbrev gmlY (t : ℝ) : ℝ := Real.exp (Real.exp (-t) - 1)

private lemma gmlYU (t : ℝ) : gmlY t * gmlU t = 1 := by
  rw [← Real.exp_add, show Real.exp (-t) - 1 + (1 - Real.exp (-t)) = 0 by ring, Real.exp_zero]

example : ∃ L : ℝ, Tendsto (fun t => gmlY t * gmlU t) atTop (𝓝 L) ∧
    ‖L - 1‖ ≤ 1 * (‖gmlY 0 * Real.exp (-0) * gmlU 0‖ +
      ∫ t in Ioi (0 : ℝ), ‖gmlY t * (-Real.exp (-t) - 0 * Real.exp (-t)) * gmlU t‖) :=
  gellMannLow_incoming_comparison gmlU gmlY (fun t => Real.exp (-t)) (fun _ => 0)
    (fun t => Real.exp (-t)) (fun t => -Real.exp (-t)) 1 one_pos
    (fun t _ => by
      convert ((hasDerivAt_neg t).exp.const_sub 1).exp using 1
      simp only [inv_one, one_smul]
      ring)
    (fun t _ => by
      convert ((hasDerivAt_neg t).exp.sub_const 1).exp using 1
      simp only [inv_one, one_smul, add_zero]
      ring)
    (fun t _ => by simpa using (hasDerivAt_neg t).exp)
    (fun t _ => by ring)
    (gmlYU 0)
    (by
      refine IntegrableOn.congr_fun (f := fun t => -Real.exp (-t)) (integrableOn_exp_neg_Ioi 0).neg
        (fun t _ => ?_) measurableSet_Ioi
      simp only
      rw [zero_mul, sub_zero, mul_comm (gmlY t), mul_assoc, mul_comm _ (gmlU t),
        mul_comm (gmlU t), gmlYU, mul_one])
    (by
      refine Real.tendsto_exp_neg_atTop_nhds_zero.congr fun t => ?_
      rw [mul_comm (gmlY t), mul_assoc, mul_comm _ (gmlU t), mul_comm (gmlU t), gmlYU, mul_one])

-- Known answer: the comparison product is identically one, so its limit is `1`.
example : Tendsto (fun t => gmlY t * gmlU t) atTop (𝓝 1) := by
  simp only [gmlYU]
  exact tendsto_const_nhds

end Coelestis.QuantumFieldTheory
