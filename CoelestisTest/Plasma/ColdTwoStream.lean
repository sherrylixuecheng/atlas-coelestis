import Coelestis.Plasma.ColdTwoStream

set_option autoImplicit false

open Coelestis.Plasma

example : ∃ ω : ℂ, 0 < ω.im ∧ ω - 1 ≠ 0 ∧ ω + 1 ≠ 0 ∧
    (ω^2 - 1^2)^2 = 2 * 1 * (ω^2 + 1^2) := by
  exact_mod_cast (coldTwoStream_growing_iff 1 1 (by norm_num)).2 (by norm_num)

/-- Known answer at `a = √3`, `p = 4`: `ω = i` is a purely growing root,
`(i² − 3)² = 16 = 2·4·(i² + 3)`. The theorem then recovers `0 < a² = 3 < 2p = 8`. -/
example : 0 < Real.sqrt 3 ^ 2 ∧ Real.sqrt 3 ^ 2 < 2 * 4 := by
  have ha : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  apply (coldTwoStream_growing_iff (Real.sqrt 3) 4 (by norm_num)).1
  refine ⟨Complex.I, by simp, ?_, ?_, ?_⟩
  · intro h
    have := congrArg Complex.im h
    simp at this
  · intro h
    have := congrArg Complex.im h
    simp at this
  · rw [ha, Complex.I_sq]
    norm_num

/-- Non-unit growing case `a = 1`, `p = 2` (`a² = 1 < 4`): an unstable root exists. -/
example : ∃ ω : ℂ, 0 < ω.im ∧ ω - 1 ≠ 0 ∧ ω + 1 ≠ 0 ∧
    (ω^2 - 1^2)^2 = 2 * 2 * (ω^2 + 1^2) := by
  exact_mod_cast (coldTwoStream_growing_iff 1 2 (by norm_num)).2 (by norm_num)
