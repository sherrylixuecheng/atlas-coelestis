import Coelestis.AdvancedQuantum.JostExponentialDecayLevinson

set_option autoImplicit false

open Set Complex Filter Topology Metric
open scoped Real

namespace Coelestis.AdvancedQuantum

private lemma jlzt_free (k : ℂ) : jostFunctionInf (fun _ => 0) k = -1 := by
  have h : ∀ R : ℝ, 0 ≤ R → jostFunction R (fun _ => 0) k = -1 := fun R hR => by
    rw [jostFunction_eq_neg_one_sub_integral R _ hR continuousOn_const k]
    simp
  have hT : Tendsto (fun R : ℝ => jostFunction R (fun _ => 0) k) atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun R hR => (h R hR).symm⟩)
  exact hT.limUnder_eq

private lemma jlzt_free_decay : ∀ r : ℝ, 0 ≤ r →
    ‖(fun _ : ℝ => (0 : ℂ)) r‖ ≤ 1 * Real.exp (-(1 * r)) := fun r _ => by
  simp only [norm_zero]; positivity

/-- Known answer: for `V = 0` (no bound states, no threshold zero) the constant argument
`θ ≡ π` of `F ≡ -1` has zero winding, and the theorem forces `N = 0`. -/
example : Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf (fun _ => 0) k = 0} = 0 := by
  have hθ : ∀ k : ℝ, 0 < k → jostFunctionInf (fun _ => 0) k =
      ‖jostFunctionInf (fun _ => 0) k‖ * exp ((π : ℝ) * I) := fun k _ => by
    rw [jlzt_free, Complex.exp_pi_mul_I]; simp
  obtain ⟨θ₀, θ₁, h0, h1, hc⟩ := jostFunctionInf_levinson (fun _ => 0) 1 1 one_pos
    continuousOn_const jlzt_free_decay (fun _ _ => rfl) (fun _ => π) continuousOn_const hθ
  have e0 : θ₀ = π := tendsto_nhds_unique h0 tendsto_const_nhds
  have e1 : θ₁ = π := tendsto_nhds_unique h1 tendsto_const_nhds
  have hF0 : jostFunctionInf (fun _ : ℝ => (0 : ℂ)) 0 ≠ 0 := by rw [jlzt_free]; norm_num
  rw [e0, e1, sub_self, if_neg hF0, add_zero] at hc
  have := mul_eq_zero.mp hc.symm
  rcases this with h | h
  · exact absurd h Real.pi_ne_zero
  · exact_mod_cast h

/-- Witness with a potential that is not compactly supported: `V(r) = -e^{-r}`. -/
private lemma jlzt_decay : ∀ r : ℝ, 0 ≤ r →
    ‖(fun r : ℝ => -(Real.exp (-r) : ℂ)) r‖ ≤ 1 * Real.exp (-(1 * r)) := by
  intro r _
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
  exact le_rfl

private lemma jlzt_cont : ContinuousOn (fun r : ℝ => -(Real.exp (-r) : ℂ)) (Ici 0) := by
  fun_prop

private lemma jlzt_real : ∀ r : ℝ, 0 ≤ r → ((fun r : ℝ => -(Real.exp (-r) : ℂ)) r).im = 0 :=
  fun r _ => by
    show (-(Real.exp (-r) : ℂ)).im = 0
    rw [Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- For `V(r) = -e^{-r}` every bound-state zero lies on `i·(0, 1]` (`-V ≤ 1`) and is simple. -/
example (k : ℂ) (hk : 0 < k.im) (hF : jostFunctionInf (fun r : ℝ => -(Real.exp (-r) : ℂ)) k = 0) :
    k.re = 0 ∧ k.im ^ 2 ≤ 1 := by
  refine jostFunctionInf_upper_zero_eq _ 1 1 one_pos jlzt_cont jlzt_decay jlzt_real 1
    (fun r _ => ?_) k hk hF
  simp only [Complex.neg_re, Complex.ofReal_re, neg_neg]
  exact Real.exp_le_one_iff.mpr (by linarith)

/-- The same potential has finitely many zeros in the closed upper half-plane, and the Levinson
count applies to a continuous argument that exists. -/
example : ∃ θ : ℝ → ℝ, ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
    0 ≤ θ₁ - θ₀ := by
  obtain ⟨θ, hθc, hθ⟩ := jostFunctionInf_continuous_arg_exists _ 1 1 one_pos jlzt_cont
    jlzt_decay jlzt_real
  obtain ⟨θ₀, θ₁, h0, h1, hc⟩ := jostFunctionInf_levinson _ 1 1 one_pos jlzt_cont jlzt_decay
    jlzt_real θ hθc hθ
  refine ⟨θ, θ₀, θ₁, h0, h1, ?_⟩
  rw [hc]
  have : (0 : ℝ) ≤ (if jostFunctionInf (fun r : ℝ => -(Real.exp (-r) : ℂ)) 0 = 0 then 1 / 2
    else 0) := by split_ifs <;> norm_num
  exact mul_nonneg Real.pi_pos.le (add_nonneg (Nat.cast_nonneg _) this)

example : Set.Finite {k : ℂ | 0 ≤ k.im ∧
    jostFunctionInf (fun r : ℝ => -(Real.exp (-r) : ℂ)) k = 0} :=
  jostFunctionInf_zeros_finite _ 1 1 one_pos jlzt_cont jlzt_decay

end Coelestis.AdvancedQuantum
