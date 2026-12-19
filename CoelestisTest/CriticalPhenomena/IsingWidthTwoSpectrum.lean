import Coelestis.CriticalPhenomena.IsingWidthTwoSpectrum

/-! # CP-05 · Width-two rate and pressure at zero coupling -/

set_option autoImplicit false
open Filter Matrix Coelestis.CriticalPhenomena
open scoped Matrix Topology

example : isingWidthTwoRate 0 = 4 := by
  have hs : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num [isingWidthTwoRate, hs]

example : ∃ v : (Fin 2 → Bool) → ℝ, (∀ a, 0 < v a) ∧
    isingTorusTransfer 1 0 *ᵥ v = isingWidthTwoRate 0 • v :=
  (ising_width_two_positive_rate 0).2

example : Tendsto
    (fun h : ℕ => Real.log (isingTorusPartition 1 h 0) / ((h : ℝ) + 1) / 2)
    atTop (𝓝 (Real.log (isingWidthTwoRate 0) / 2)) :=
  ising_width_two_pressure 0
