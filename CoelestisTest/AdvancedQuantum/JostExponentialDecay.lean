import Coelestis.AdvancedQuantum.JostExponentialDecay

set_option autoImplicit false

open Set Complex Filter Topology

namespace Coelestis.AdvancedQuantum

/-- Known answer: with no potential every cut-off Jost function is `-1`, hence so is the limit. -/
example (k : ℂ) : jostFunctionInf (fun _ => 0) k = -1 := by
  have h : ∀ R : ℝ, 0 ≤ R → jostFunction R (fun _ => 0) k = -1 := fun R hR => by
    rw [jostFunction_eq_neg_one_sub_integral R _ hR continuousOn_const k]
    simp
  have hT : Tendsto (fun R : ℝ => jostFunction R (fun _ => 0) k) atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun R hR => (h R hR).symm⟩)
  exact hT.limUnder_eq

/-- Witness for the hypotheses with a potential that is not compactly supported:
`V(r) = -e^{-r}` satisfies `|V(r)| ≤ 1 · e^{-1·r}`. -/
private lemma jed_test_decay : ∀ r : ℝ, 0 ≤ r →
    ‖(fun r : ℝ => -(Real.exp (-r) : ℂ)) r‖ ≤ 1 * Real.exp (-(1 * r)) := by
  intro r _
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
  exact le_rfl

private lemma jed_test_cont : ContinuousOn (fun r : ℝ => -(Real.exp (-r) : ℂ)) (Ici 0) := by
  fun_prop

/-- The analyticity theorem applies to `V(r) = -e^{-r}`: analytic on `Im k > -1/2`,
in particular at `k = -0.4 i`, below the real axis. -/
example : AnalyticAt ℂ (jostFunctionInf fun r : ℝ => -(Real.exp (-r) : ℂ)) (-(2 / 5) * I) := by
  have h := (jostFunctionInf_analyticOnNhd _ 1 1 one_pos jed_test_cont jed_test_decay).2
  exact h _ (by simp; norm_num)

/-- High-energy limit and no real zeros for the same (real) well. -/
example : Tendsto (jostFunctionInf fun r : ℝ => -(Real.exp (-r) : ℂ))
    (Bornology.cobounded ℂ ⊓ 𝓟 {k : ℂ | 0 ≤ k.im}) (𝓝 (-1)) :=
  jostFunctionInf_tendsto_neg_one _ 1 1 one_pos jed_test_cont jed_test_decay

example (k : ℝ) (hk : k ≠ 0) : jostFunctionInf (fun r : ℝ => -(Real.exp (-r) : ℂ)) k ≠ 0 :=
  (jostFunctionInf_ne_zero_of_real _ 1 1 one_pos jed_test_cont jed_test_decay
    (fun r _ => by
      show (-(Real.exp (-r) : ℂ)).im = 0
      rw [Complex.neg_im, Complex.ofReal_im, neg_zero]) k hk).2

end Coelestis.AdvancedQuantum
