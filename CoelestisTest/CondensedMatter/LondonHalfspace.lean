import Coelestis.CondensedMatter.LondonHalfspace

open Coelestis.CondensedMatter

-- Unit penetration length, with surface field one.
example :
    ∀ x : ℝ, 0 ≤ x → Real.exp (-x) = Real.exp 0 * Real.exp (-x / 1) := by
  refine london_halfspace_decay (fun x => Real.exp (-x)) (fun x => -Real.exp (-x))
    1 (by norm_num) ?_ ?_ Real.tendsto_exp_neg_atTop_nhds_zero
  · intro x _
    simpa [mul_neg] using (hasDerivAt_id x).neg.exp
  · intro x _
    have h := (hasDerivAt_id x).neg.exp.neg
    convert h using 1
    · rfl
    · simp

example : Real.exp (-(1 : ℝ) / 1) = (Real.exp 1)⁻¹ := by
  simp [Real.exp_neg]
