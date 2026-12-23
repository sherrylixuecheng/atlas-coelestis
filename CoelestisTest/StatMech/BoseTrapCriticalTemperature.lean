import Coelestis.StatMech.BoseTrapCriticalTemperature

/-!
# Tests for the ideal Bose gas in an isotropic harmonic trap

Non-vacuity: `ħω = 1`, `N = 8 ζ(3)` gives `k_B T_c = 2`, so `kT = 1` satisfies every hypothesis
of the condensate-fraction theorem. Known answers: the density of states and the `μ = 0`
occupation at special points, the Bose integral in the `riemannZeta` form `2 Re ζ(3)`,
`N_ex = ζ(3)` at `kT = ħω`, and `N₀/N = 7/8` at `T/T_c = 1/2` and `61/125` (= 0.488)
at `T/T_c = 4/5`.
-/

set_option autoImplicit false

namespace CoelestisTest.StatMech.BoseTrapCriticalTemperature

open MeasureTheory Set Coelestis.StatMech

/-- `g(2) = 2² / (2 · 1³) = 2` at `ħω = 1`. -/
example : harmonicTrapDOS 1 2 = 2 := by norm_num [harmonicTrapDOS]

/-- At `ε = kT ln 2` the `μ = 0` occupation is `1 / (2 − 1) = 1`. -/
example : boseOccupationZeroMu 1 (Real.log 2) = 1 := by
  unfold boseOccupationZeroMu
  rw [div_one, Real.exp_log (by norm_num)]
  norm_num

/-- The Bose integral in Mathlib's zeta form: `∫₀^∞ t² / (eᵗ − 1) dt = 2 Re ζ(3)`. -/
example : ∫ t in Ioi (0 : ℝ), t ^ 2 / (Real.exp t - 1) = 2 * (riemannZeta 3).re := by
  rw [integral_boseKernel, zetaThree_eq_riemannZeta]

/-- At `kT = ħω` the thermal population is exactly `ζ(3)`. -/
example (hbarOmega : ℝ) (hOmega : 0 < hbarOmega) :
    trapExcitedNumber hbarOmega hbarOmega = zetaThree := by
  rw [trapExcitedNumber_eq _ _ hOmega hOmega, div_self hOmega.ne', one_pow, mul_one]

/-- `k_B T_c = 2` for `ħω = 1` and `N = 8 ζ(3)`. -/
private theorem criticalKT_eight_zeta : trapCriticalKT 1 (8 * zetaThree) = 2 := by
  unfold trapCriticalKT
  rw [mul_div_cancel_right₀ 8 zetaThree_pos.ne', show (8 : ℝ) = 2 ^ 3 by norm_num,
    show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.pow_rpow_inv_natCast (x := 2) (n := 3) (by norm_num) (by norm_num), one_mul]

/-- Non-vacuity witness: all hypotheses of `trapCondensateFraction_eq` hold together. -/
example : ∃ hbarOmega kT N : ℝ, 0 < hbarOmega ∧ 0 < kT ∧ 0 < N ∧
    kT ≤ trapCriticalKT hbarOmega N :=
  ⟨1, 1, 8 * zetaThree, one_pos, one_pos, by linarith [zetaThree_pos],
    by rw [criticalKT_eight_zeta]; norm_num⟩

/-- Concrete case: `N₀ / N = 7/8` for `ħω = 1`, `N = 8 ζ(3)`, `kT = 1` (`T / T_c = 1/2`). -/
example : trapCondensateNumber 1 1 (8 * zetaThree) / (8 * zetaThree) = 7 / 8 := by
  rw [trapCondensateFraction_eq 1 1 (8 * zetaThree) one_pos one_pos
      (by linarith [zetaThree_pos]) (by rw [criticalKT_eight_zeta]; norm_num),
    criticalKT_eight_zeta]
  norm_num

/-- `N₀ / N = 7/8` at `T = T_c / 2`, for every trap and particle number. -/
example (hbarOmega N : ℝ) (hOmega : 0 < hbarOmega) (hN : 0 < N) :
    trapCondensateNumber hbarOmega (trapCriticalKT hbarOmega N / 2) N / N = 7 / 8 := by
  have hTc := trapCriticalKT_pos hbarOmega N hOmega hN
  rw [trapCondensateFraction_eq hbarOmega _ N hOmega (by positivity) hN (by linarith),
    div_right_comm, div_self hTc.ne']
  norm_num

/-- `N₀ / N = 61/125 = 0.488` at `T = (4/5) T_c`. -/
example (hbarOmega N : ℝ) (hOmega : 0 < hbarOmega) (hN : 0 < N) :
    trapCondensateNumber hbarOmega (4 / 5 * trapCriticalKT hbarOmega N) N / N = 61 / 125 := by
  have hTc := trapCriticalKT_pos hbarOmega N hOmega hN
  rw [trapCondensateFraction_eq hbarOmega _ N hOmega (by positivity) hN (by linarith),
    mul_div_assoc, div_self hTc.ne']
  norm_num

/-- The thermal population at `T_c` recovers `N` (here `N = 8 ζ(3)`). -/
example : trapExcitedNumber 1 2 = 8 * zetaThree := by
  rw [← criticalKT_eight_zeta]
  exact trapExcitedNumber_criticalKT 1 _ one_pos (by linarith [zetaThree_pos])

end CoelestisTest.StatMech.BoseTrapCriticalTemperature
