import Coelestis.AdvancedQuantum.JostShortRangeLevinson
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false

open Set Complex Filter Topology Metric
open scoped Real

namespace Coelestis.AdvancedQuantum

private lemma jsrt_free (k : ℂ) : jostFunctionInf (fun _ => 0) k = -1 := by
  have h : ∀ R : ℝ, 0 ≤ R → jostFunction R (fun _ => 0) k = -1 := fun R hR => by
    rw [jostFunction_eq_neg_one_sub_integral R _ hR continuousOn_const k]
    simp
  have hT : Tendsto (fun R : ℝ => jostFunction R (fun _ => 0) k) atTop (𝓝 (-1)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨0, fun R hR => (h R hR).symm⟩)
  exact hT.limUnder_eq

private lemma jsrt_free_int :
    MeasureTheory.IntegrableOn (fun r : ℝ => r * ‖(fun _ : ℝ => (0 : ℂ)) r‖) (Ioi 0) := by
  simpa using (MeasureTheory.integrableOn_zero :
    MeasureTheory.IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioi 0))

/-- Known answer: for `V = 0` (`F ≡ -1`, non-exceptional) the constant argument `θ ≡ π` has zero
winding, and the theorem forces `N = 0`. -/
example : Set.ncard {k : ℂ | 0 < k.im ∧ jostFunctionInf (fun _ => 0) k = 0} = 0 := by
  have hθ : ∀ k : ℝ, 0 < k → jostFunctionInf (fun _ => 0) k =
      ‖jostFunctionInf (fun _ => 0) k‖ * exp ((π : ℝ) * I) := fun k _ => by
    rw [jsrt_free, Complex.exp_pi_mul_I]; simp
  have hF0 : jostFunctionInf (fun _ : ℝ => (0 : ℂ)) 0 ≠ 0 := by rw [jsrt_free]; norm_num
  obtain ⟨θ₀, θ₁, h0, h1, hc⟩ := jostFunctionInf_levinson_shortRange (fun _ => 0)
    continuousOn_const jsrt_free_int (fun _ _ => rfl) hF0 (fun _ => π) continuousOn_const hθ
  have e0 : θ₀ = π := tendsto_nhds_unique h0 tendsto_const_nhds
  have e1 : θ₁ = π := tendsto_nhds_unique h1 tendsto_const_nhds
  rw [e0, e1, sub_self] at hc
  rcases mul_eq_zero.mp hc.symm with h | h
  · exact absurd h Real.pi_ne_zero
  · exact_mod_cast h

/-- A witness with only power-law decay: `V(r) = -(1 + r²)⁻²` (not exponentially decaying). -/
private lemma jsrt_norm (r : ℝ) :
    ‖(fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) r‖ = ((1 + r ^ 2) ^ 2)⁻¹ := by
  show ‖(((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)‖ = _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]

private lemma jsrt_contR :
    Continuous (fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) :=
  continuous_ofReal.comp (Continuous.neg (Continuous.inv₀ (f := fun r : ℝ => (1 + r ^ 2) ^ 2)
    (by fun_prop) fun r => by positivity))

private lemma jsrt_cont :
    ContinuousOn (fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) (Ici 0) :=
  jsrt_contR.continuousOn

private lemma jsrt_real :
    ∀ r : ℝ, 0 ≤ r → ((fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) r).im = 0 :=
  fun r _ => Complex.ofReal_im _

private lemma jsrt_int : MeasureTheory.IntegrableOn
    (fun r : ℝ => r * ‖(fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) r‖) (Ioi 0) := by
  refine MeasureTheory.Integrable.integrableOn ?_
  refine integrable_inv_one_add_sq.mono'
    (continuous_id.mul (continuous_norm.comp jsrt_contR)).aestronglyMeasurable
    (MeasureTheory.ae_of_all _ fun r => ?_)
  have hq : 0 < 1 + r ^ 2 := by positivity
  have habs : |r| ≤ 1 + r ^ 2 := by nlinarith [abs_nonneg r, sq_abs r, sq_nonneg (|r| - 1)]
  show ‖r * ‖(((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)‖‖ ≤ (1 + r ^ 2)⁻¹
  rw [norm_mul, norm_norm, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < ((1 + r ^ 2) ^ 2)⁻¹)]
  have e : (1 + r ^ 2)⁻¹ = (1 + r ^ 2) * ((1 + r ^ 2) ^ 2)⁻¹ := by
    rw [show ((1 + r ^ 2) ^ 2)⁻¹ = (1 + r ^ 2)⁻¹ * (1 + r ^ 2)⁻¹ by
      rw [pow_two (1 + r ^ 2), mul_inv], ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_right habs (by positivity)

/-- For `V(r) = -(1 + r²)⁻²` (power-law decay only): the real-axis bound holds, every bound-state
zero lies on `i·(0, 1]` (`-V ≤ 1`), and it is simple. -/
example (k : ℂ) (hk : 0 < k.im)
    (hF : jostFunctionInf (fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) k = 0) :
    k.re = 0 ∧ k.im ^ 2 ≤ 1 ∧
      deriv (jostFunctionInf (fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)))
        (I * (k.im : ℂ)) ≠ 0 := by
  obtain ⟨hre, hM⟩ := jostFunctionInf_upper_zero_eq_shortRange _ jsrt_cont jsrt_int jsrt_real
    k hk hF
  refine ⟨hre, hM 1 fun r _ => ?_, ?_⟩
  · show -(((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ).re ≤ 1
    rw [Complex.ofReal_re, neg_neg]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [sq_nonneg r]))
  · have hk' : k = I * (k.im : ℂ) := Complex.ext (by simp [hre]) (by simp)
    rw [hk'] at hF
    exact jostFunctionInf_bound_state_simple_shortRange _ jsrt_cont jsrt_int jsrt_real k.im hk hF

/-- The same potential: no real zeros, a continuous argument exists, and in the non-exceptional
case the Levinson count gives `θ(∞) - θ(0+) = π N ≥ 0` with finitely many zeros. -/
example (h0 : jostFunctionInf (fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) 0 ≠ 0) :
    jostFunctionInf (fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) 1 ≠ 0 ∧
      Set.Finite {k : ℂ | 0 ≤ k.im ∧
        jostFunctionInf (fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) k = 0} ∧
      ∃ θ : ℝ → ℝ, ∃ θ₀ θ₁ : ℝ, Tendsto θ (𝓝[>] 0) (𝓝 θ₀) ∧ Tendsto θ atTop (𝓝 θ₁) ∧
        0 ≤ θ₁ - θ₀ := by
  refine ⟨by exact_mod_cast (jostFunctionInf_ne_zero_of_real_shortRange _ jsrt_cont jsrt_int
    jsrt_real 1 one_ne_zero).2,
    jostFunctionInf_zeros_finite_shortRange _ jsrt_cont jsrt_int jsrt_real h0, ?_⟩
  obtain ⟨θ, hθc, hθ⟩ := jostFunctionInf_continuous_arg_exists_shortRange _ jsrt_cont jsrt_int
    jsrt_real
  obtain ⟨θ₀, θ₁, h1, h2, hc⟩ := jostFunctionInf_levinson_shortRange _ jsrt_cont jsrt_int
    jsrt_real h0 θ hθc hθ
  exact ⟨θ, θ₀, θ₁, h1, h2, by rw [hc]; exact mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _)⟩

/-- Decay of the bound state for the same potential (complex `V` allowed in general). -/
example (κ : ℝ) (hκ : 0 < κ)
    (hF : jostFunctionInf (fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) (I * κ) = 0) :
    ∃ A : ℝ, ∀ R s, 0 ≤ s → s ≤ R → ‖regularSolution R
      (fun r : ℝ => (((-((1 + r ^ 2) ^ 2)⁻¹ : ℝ)) : ℂ)) (I * κ) s‖ ≤ A * Real.exp (-(κ * s)) :=
  regularSolution_bound_state_decay_shortRange _ jsrt_cont jsrt_int hκ hF

end Coelestis.AdvancedQuantum
