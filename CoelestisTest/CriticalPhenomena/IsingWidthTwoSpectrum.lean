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

/-- Known answer at nonzero coupling K = (log 2)/4, where e^{4K} = 2: the reduced
aligned/opposed block is [[3, 2], [2, 3/2]], whose Perron root is (9 + √73)/4. -/
private theorem widthTwoRate_quarterLogTwo :
    isingWidthTwoRate (Real.log 2 / 4) = (9 + Real.sqrt 73) / 4 := by
  have hA : Real.exp (4 * (Real.log 2 / 4)) = 2 := by
    rw [show 4 * (Real.log 2 / 4) = Real.log 2 by ring, Real.exp_log (by norm_num)]
  have hD : Real.exp (-4 * (Real.log 2 / 4)) = 1 / 2 := by
    rw [show -4 * (Real.log 2 / 4) = -Real.log 2 by ring, Real.exp_neg,
      Real.exp_log (by norm_num), one_div]
  have hs : Real.sqrt ((2 + 1 - (1 / 2 + 1)) ^ 2 + 16) = Real.sqrt 73 / 2 := by
    rw [show ((2 : ℝ) + 1 - (1 / 2 + 1)) ^ 2 + 16 = 73 / 2 ^ 2 by norm_num,
      Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  simp only [isingWidthTwoRate, hA, hD, hs]
  ring

/-- The rate is a root of the reduced characteristic polynomial
r² − (A + D) r + (A D − 4) = r² − (9/2) r + 1/2, and the 4×4 transfer matrix has a
positive eigenvector for it. -/
example : isingWidthTwoRate (Real.log 2 / 4) ^ 2 -
      9 / 2 * isingWidthTwoRate (Real.log 2 / 4) + 1 / 2 = 0 ∧
    ∃ v : (Fin 2 → Bool) → ℝ, (∀ a, 0 < v a) ∧
      isingTorusTransfer 1 (Real.log 2 / 4) *ᵥ v = ((9 + Real.sqrt 73) / 4) • v := by
  refine ⟨?_, ?_⟩
  · rw [widthTwoRate_quarterLogTwo]
    have h73 := Real.sq_sqrt (show (0 : ℝ) ≤ 73 by norm_num)
    nlinarith [h73]
  · rw [← widthTwoRate_quarterLogTwo]
    exact (ising_width_two_positive_rate _).2
