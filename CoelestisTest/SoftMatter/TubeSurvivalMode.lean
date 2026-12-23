import Coelestis.SoftMatter.TubeSurvivalMode

/-! # PS-11 · Absorbing tube walk with three and four sites -/

set_option autoImplicit false

open Coelestis.SoftMatter

example :
    Real.cos (Real.pi / 2) * Real.sin (Real.pi / 2) ≤ tubeSurvival 2 1 1 ∧
      Real.sin (Real.pi / 2) * tubeSurvival 2 1 1 ≤ Real.cos (Real.pi / 2) * Real.sin (Real.pi / 2) := by
  simpa using tube_survival_first_mode_bounds 2 (by decide) 1 1 (by decide)

example : tubeSurvival 3 2 1 = 1 / 4 := by norm_num [tubeSurvival]

example : tubeSurvival 2 1 1 = 0 := by norm_num [tubeSurvival]

/-- A non-degenerate case `m = 3`, `n = 2`, `i = 1` (survival `1/4`): the first-mode bounds
`cos²(π/3) sin(π/3) ≤ 1/4` and `sin(π/3) · (1/4) ≤ cos²(π/3) sin(π/3)` with non-zero mode. -/
example :
    Real.cos (Real.pi / 3) ^ 2 * Real.sin (1 * (Real.pi / 3)) ≤ 1 / 4 ∧
      Real.sin (Real.pi / 3) * (1 / 4) ≤ Real.cos (Real.pi / 3) ^ 2 * Real.sin (1 * (Real.pi / 3)) := by
  have h := tube_survival_first_mode_bounds 3 (by decide) 2 1 (by decide)
  have hs : tubeSurvival 3 2 1 = 1 / 4 := by norm_num [tubeSurvival]
  simp only [hs, Nat.cast_ofNat, Nat.cast_one] at h
  exact h

/-- The cubic inverse first-mode rate with holding scale `c = 1`: the limit is `8/π²`. -/
example : Filter.Tendsto (fun N : ℕ => (1 * (N : ℝ) / (1 - Real.cos (Real.pi / (2 * (N : ℝ))))) /
    (N : ℝ) ^ 3) Filter.atTop (nhds (8 * 1 / Real.pi ^ 2)) :=
  tube_inverse_mode_rate_cubic 1
