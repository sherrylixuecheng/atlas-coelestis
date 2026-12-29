import Coelestis.QuantumFieldTheory.SchwingerSwitchedEnergyFrame

/-! The massless crossing has pure diabatic endpoint eigenvectors. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : Complex.normSq (1 : ℂ) + Complex.normSq (0 : ℂ) = 1 ∧
    (0 : ℂ) * 1 - (-1) * 0 = -(Real.sqrt ((-1 : ℝ) ^ 2 + 0 ^ 2) : ℂ) * 0 ∧
    (1 : ℂ) * 0 + 0 * 1 = -(Real.sqrt ((1 : ℝ) ^ 2 + 0 ^ 2) : ℂ) * 0 := by
  norm_num

example : ‖(0 : ℂ) * 1 - 1 * 0‖ = 0 ∧ ‖star (1 : ℂ) * 0 - star (0 : ℂ) * 1‖ = 0 := by
  simp

end Coelestis.QuantumFieldTheory
