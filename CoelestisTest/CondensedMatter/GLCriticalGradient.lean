import Coelestis.CondensedMatter.GLCriticalGradient

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

example : ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => ∫ x in -(n:ℝ)..(n:ℝ),
    (-(Real.exp x) / (1 + Real.exp x)^2)^2) atTop (𝓝 L) := by
  let f (x : ℝ) := 1 / (1 + Real.exp x)
  let df (x : ℝ) := -(Real.exp x) / (1 + Real.exp x)^2
  have hden (x : ℝ) : 0 < 1 + Real.exp x := by positivity
  refine gl_critical_gradient_limit f df ?_ ?_ ?_ ?_ ?_
  · intro x
    refine ⟨div_pos (by norm_num) (hden x), ?_⟩
    exact (div_lt_one (hden x)).mpr (by linarith [Real.exp_pos x])
  · intro x
    have he := (Real.hasDerivAt_exp x).const_add 1
    have h := (hasDerivAt_const x (1 : ℝ)).div he (hden x).ne'
    simpa [f, df, Pi.div_def] using h
  · unfold df
    exact Real.continuous_exp.neg.div ((continuous_const.add Real.continuous_exp).pow 2)
      (fun x => pow_ne_zero 2 (hden x).ne')
  · intro x
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos x)) (by positivity)
  · intro x
    apply (le_div_iff₀ (show 0 < (1 + Real.exp x)^2 by positivity)).2
    nlinarith [Real.exp_pos x, sq_nonneg (Real.exp x)]

end Coelestis.CondensedMatter
