import Coelestis.Plasma.ElectronDebyeLength

/-!
# Tests for the electron-only Debye length (PL-02)

Known answers: the plasma is neutral at zero potential, the sheet profile equals `φ₀` at the
sheet, and in units with `ε₀ = k_B = T = n = e = 1` the Debye length is `1`.
Witness: all hypotheses of the screened-solution theorem hold together at unit constants.
-/

namespace Coelestis.Plasma.Test

set_option autoImplicit false

/-- Bulk neutrality: the charge density vanishes at zero potential. -/
example (n e kB T : ℝ) : electronIonChargeDensity n e kB T 0 = 0 := by
  simp [electronIonChargeDensity]

/-- The sheet profile takes the value `φ₀` at the sheet. -/
example (φ0 lD : ℝ) : debyeSheetPotential φ0 lD 0 = φ0 := by
  simp [debyeSheetPotential]

/-- In unit constants the electron Debye length is `1`. -/
example : electronDebyeLength 1 1 1 1 1 = 1 := by
  simp [electronDebyeLength]

/-- Non-vacuity: unit constants satisfy the hypotheses, at `x = 1`. -/
example : 1 * deriv (deriv (debyeSheetPotential 2 (electronDebyeLength 1 1 1 1 1))) 1 =
    -linearizedElectronChargeDensity 1 1 1 1
      (debyeSheetPotential 2 (electronDebyeLength 1 1 1 1 1) 1) :=
  electron_debye_sheet_solves_linearized 1 1 1 1 1 2 1 one_pos one_pos one_pos one_pos
    one_ne_zero one_ne_zero

/-- The linearization bound applies to a small potential. -/
example : |electronIonChargeDensity 1 1 1 1 (1 / 2) -
    linearizedElectronChargeDensity 1 1 1 1 (1 / 2)| ≤ |1 * 1| * (1 * (1 / 2) / (1 * 1)) ^ 2 :=
  electron_charge_density_linearization_error 1 1 1 1 (1 / 2)
    (by rw [abs_le]; constructor <;> norm_num)

/-- Non-unit constants `ε₀ = 2`, `k_B = 1`, `T = 8`, `n = 1`, `e = 2`: `λ_D² = 16/4 = 4`. -/
example : electronDebyeLength 2 1 8 1 2 ^ 2 = 4 ∧ 0 < electronDebyeLength 2 1 8 1 2 := by
  have h := electronDebyeLength_sq 2 1 8 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Known answer: `λ_D = √4 = 2`. -/
example : electronDebyeLength 2 1 8 1 2 = 2 := by
  rw [electronDebyeLength, show (2 : ℝ) * 1 * 8 / (1 * 2 ^ 2) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- The screened sheet `φ₀ = 5` solves the linearized Poisson equation at `x = 3`. -/
example : 2 * deriv (deriv (debyeSheetPotential 5 (electronDebyeLength 2 1 8 1 2))) 3 =
    -linearizedElectronChargeDensity 1 2 1 8
      (debyeSheetPotential 5 (electronDebyeLength 2 1 8 1 2) 3) :=
  electron_debye_sheet_solves_linearized 2 1 8 1 2 5 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Linearization error at `e φ/(k_B T) = 2·1/8 = 1/4`: at most `|e n| (1/4)² = 1/8`. -/
example : |electronIonChargeDensity 1 2 1 8 1 - linearizedElectronChargeDensity 1 2 1 8 1| ≤
    1 / 8 := by
  have h := electron_charge_density_linearization_error 1 2 1 8 1
    (by rw [abs_le]; constructor <;> norm_num)
  norm_num at h
  linarith

end Coelestis.Plasma.Test
