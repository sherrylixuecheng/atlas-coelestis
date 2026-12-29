import Coelestis.CriticalPhenomena.IsingSmallWidthOnsager

/-! # CP-05 · Positive transfer witnesses and the single-site rate -/

set_option autoImplicit false
open Matrix Coelestis.CriticalPhenomena

example : ∃ v : (Fin 2 → Bool) → ℝ, (∀ i, 0 < v i) ∧
    isingTorusTransfer 1 1 *ᵥ v = isingWidthTwoRate 1 • v :=
  (ising_width_two_positive_rate 1).2

example : 1 / 2 * Real.log (2 * Real.sinh (2 * (Real.log 2 / 2))) +
    1 / 2 * onsagerDispersion (Real.log 2 / 2) (1 / 2) = Real.log 3 := by
  rw [show 2 * (Real.log 2 / 2) = Real.log 2 by ring, Real.sinh_eq, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2), onsagerDispersion,
    show 2 * (Real.log 2 / 2) = Real.log 2 by ring, Real.sinh_eq, Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 2),
    show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  norm_num
  have hs : Real.sqrt ((37 / 12 : ℝ) ^ 2 - 1) = 35 / 12 := by
    rw [show (37 / 12 : ℝ) ^ 2 - 1 = (35 / 12) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 35 / 12)]
  rw [Real.arcosh, hs, show (37 / 12 : ℝ) + 35 / 12 = 6 by norm_num,
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num)]
  ring
