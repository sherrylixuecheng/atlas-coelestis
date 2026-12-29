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

/-! CD-18 restore: the three-dimensional London equation. -/

-- Known answer: `∇ × (x ẑ) = −ŷ`.
example (p : Space) : Space.curl (londonPlanarField id) p = WithLp.toLp 2 ![0, -1, 0] := by
  simpa using london_planar_curl id p differentiableAt_id

-- Non-vacuity: `f(x) = e^{-x}` with `λ = 1` satisfies all hypotheses of the 3D theorem.
example : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) = Real.exp (-0) * Real.exp (-x / 1) := by
  have hd : deriv (fun x : ℝ => Real.exp (-x)) = fun x => -Real.exp (-x) := by
    funext x
    simpa using ((hasDerivAt_id x).neg.exp).deriv
  have hdd : deriv (deriv (fun x : ℝ => Real.exp (-x))) = fun x => Real.exp (-x) := by
    rw [hd]
    funext x
    simpa using ((hasDerivAt_id x).neg.exp.neg).deriv
  have h := london_halfspace_decay_of_curl_curl (fun x => Real.exp (-x)) 1 one_pos
    (by fun_prop : ContDiff ℝ 2 fun x : ℝ => Real.exp (-x)).contDiffOn
    (by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).continuousWithinAt
    (fun p _ => by
      rw [london_planar_curl_curl _ p (Filter.Eventually.of_forall fun y => by fun_prop)
        (by rw [hd]; fun_prop), hdd]
      ext i
      fin_cases i <;> simp [londonPlanarField])
    (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero)
  exact h.2
