import Coelestis.Nuclear.CountingStatistics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# NR-07 · Counting-statistics tests

Known answers: a nucleus with `λ = 1` decays within one half-life `t = ln 2` with probability
`1/2`, so two such nuclei give exactly one decay with probability `1/2`; `Po(μ)` gives no count
with probability `e^{−μ}`; `Po(3)` has variance `3`; a detector of efficiency `1/2` thins `Po(2)`
to `Po(1)`. Witnesses show that the hypotheses can hold together: independent exponential
lifetimes on the product space `Fin N₀ → ℝ`; `p_n = 1/n` with `n p_n = 1` for the Poisson limit;
decay constants `λ_n = ln((n+1)/n)` with `t = 1`, for which `n (1 − e^{−λ_n}) = n/(n+1) → 1`.
-/

namespace Coelestis.Nuclear.Test

open MeasureTheory ProbabilityTheory Filter Topology unitInterval Coelestis.Nuclear
open scoped NNReal

/-- Known answer: within one half-life a nucleus decays with probability `1/2`. -/
private theorem decayProb_halfLife : (decayProb 1 (Real.log 2) : ℝ) = 1 / 2 := by
  rw [decayProb_coe (by simpa using Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)), one_mul,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- Known answer: two nuclei counted for one half-life give exactly one decay with
probability `2 · (1/2) · (1/2) = 1/2`. -/
example : (binomial 2 (decayProb 1 (Real.log 2))).real {1} = 1 / 2 := by
  rw [binomial_real_singleton, decayProb_halfLife]
  norm_num

/-- Known answer: no count with probability `e^{−μ}`. -/
example (μ : ℝ≥0) : (poissonMeasure μ).real {0} = Real.exp (-(μ : ℝ)) := by
  rw [poissonMeasure_real_singleton]; simp

/-- Known answer: `Var Po(3) = 3`. -/
example : variance (fun n : ℕ => (n : ℝ)) (poissonMeasure 3) = 3 := by
  rw [variance_poissonMeasure]; simp

/-- Known answer: efficiency `1/2` thins `Po(2)` to `Po(1)`. -/
example : (poissonMeasure 2).bind (fun n => binomial n ⟨1 / 2, by norm_num, by norm_num⟩) =
    poissonMeasure 1 := by
  rw [poissonMeasure_bind_binomial]
  congr 1
  ext
  simp only [NNReal.coe_mul, coe_toNNReal, NNReal.coe_ofNat, NNReal.coe_one]
  norm_num

private instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- Non-vacuity of the binomial theorem: three nuclei with independent exponential lifetimes,
realized as the coordinates of the product space with the product of exponential laws. -/
example (t : ℝ) :
    HasLaw (decayCount (fun (i : Fin 3) (ω : Fin 3 → ℝ) => ω i) t)
      (binomial 3 (decayProb 1 t)) (Measure.pi fun _ => expMeasure 1) :=
  hasLaw_decayCount_binomial one_pos (fun i => measurable_pi_apply i)
    (iIndepFun_pi (X := fun _ (x : ℝ) => x) fun _ => measurable_id.aemeasurable)
    (fun i => (measurePreserving_eval (fun _ => expMeasure 1) i).hasLaw) t

/-- Non-vacuity of the Poisson limit: `p_n = 1/n`, so `n p_n = 1` for `n ≥ 1`;
then `Bin(n, 1/n){0} → e^{−1}`. -/
example : Tendsto (fun n : ℕ => (binomial n (Set.projIcc 0 1 zero_le_one (1 / (n : ℝ)))).real {0})
    atTop (𝓝 (Real.exp (-1))) := by
  have hMean : Tendsto (fun n : ℕ => (n : ℝ) * (Set.projIcc 0 1 zero_le_one (1 / (n : ℝ)) : ℝ))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Set.projIcc_of_mem _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; exact hn'⟩]
    field_simp
    simp
  have := tendsto_binomial_poissonMeasure hMean 0
  rw [poissonMeasure_real_singleton] at this
  simpa using this

/-- Non-vacuity of the decay form of the Poisson limit: `λ_n = ln((n+1)/n) ≥ 0`, `t = 1`. -/
example : Tendsto (fun n : ℕ => (binomial n (decayProb (Real.log ((n + 1) / n)) 1)).real {0})
    atTop (𝓝 (Real.exp (-((1 : ℝ≥0) : ℝ)) * ((1 : ℝ≥0) : ℝ) ^ 0 / (Nat.factorial 0))) := by
  have hlam : ∀ n : ℕ, 0 ≤ Real.log (((n : ℝ) + 1) / n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · apply Real.log_nonneg
      rw [le_div_iff₀ (by exact_mod_cast hn)]
      linarith
  refine tendsto_decayCount_poisson hlam zero_le_one ?_ 0
  have hval : ∀ n : ℕ, (n : ℝ) * (1 - Real.exp (-(Real.log (((n : ℝ) + 1) / n) * 1))) =
      n / (n + 1) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_one, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
      ring
  simp only [hval, NNReal.coe_one]
  exact tendsto_natCast_div_add_atTop (1 : ℝ)

end Coelestis.Nuclear.Test
