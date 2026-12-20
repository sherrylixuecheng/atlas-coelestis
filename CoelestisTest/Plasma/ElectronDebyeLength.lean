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

end Coelestis.Plasma.Test
