import Coelestis.ContinuumMechanics.KolmogorovForcingRemainder

/-! # FL-15 · Four-fifths remainder with a genuine quadratic forcing

Witness (W): dissipation `ε = 1`, forcing correction `q s = s²` (so `C = 1`), and the
regular solution `W t = -4t/5 + t³/7` of `(t⁴ W)' = -4ε t⁴ + t⁴ q(t)`, at `r = 2`.

Known answer (K): for this exact solution `W r / r + 4ε/5 = r²/7`, so at `r = 2` the
normalized deviation is `4/7` and the bound `C r²/7` is attained (the estimate is sharp).
-/

set_option autoImplicit false

open Coelestis.ContinuumMechanics

-- Known answer: the normalized deviation of the exact solution at `r = 2` is `4/7`.
example : |(-4 * 2 / 5 + 2 ^ 3 / 7 : ℝ) / 2 + (4 / 5 : ℝ) * 1| = 4 / 7 := by
  norm_num [abs_of_pos]

-- Witness: nonzero dissipation and forcing; the bound is attained.
example : |(-4 * 2 / 5 + 2 ^ 3 / 7 : ℝ) / 2 + (4 / 5 : ℝ) * 1| ≤ 1 * (2 : ℝ) ^ 2 / 7 := by
  apply kolmogorov_quadratic_forcing_bound (fun t => -4 * t / 5 + t ^ 3 / 7) (fun s => s ^ 2)
  · norm_num
  · exact continuous_pow 2
  · intro s _
    have h := ((hasDerivAt_pow 5 s).const_mul (-4 / 5 : ℝ)).add ((hasDerivAt_pow 7 s).div_const 7)
    convert h using 1
    · funext t; simp only [Pi.add_apply]; ring
    · push_cast; ring
  · intro s _
    rw [abs_of_nonneg (sq_nonneg s), one_mul]
