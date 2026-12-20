import Coelestis.QuantumFieldTheory.UnruhMellinBoundary
import Coelestis.QuantumFieldTheory.UnruhOccupation
import Coelestis.QuantumFieldTheory.UnruhDoublePoleJump
set_option autoImplicit false
open Complex
namespace Coelestis.QuantumFieldTheory
/-- QF-24 parent assembly: Mellin boundary ratio and thermal Rindler weights. -/
theorem unruh_parent_assembly (σ ω x : ℝ) (hx : 0 < x) :
    ‖((-I : ℂ) ^ (-(σ : ℂ) - (ω : ℂ) * I) * Complex.Gamma ((σ : ℂ) + (ω : ℂ) * I))‖ =
      Real.exp (-Real.pi * ω) * ‖((I : ℂ) ^ (-(σ : ℂ) - (ω : ℂ) * I) * Complex.Gamma ((σ : ℂ) + (ω : ℂ) * I))‖ ∧
    (let q := Real.exp (-x)
     HasSum (fun n : ℕ => (1 - q) * q ^ n) 1 ∧
     HasSum (fun n : ℕ => (n : ℝ) * ((1 - q) * q ^ n)) (1 / (Real.exp x - 1))) := by
  constructor
  · change ‖unruhMellinCoefficient σ ω (-I)‖ = Real.exp (-Real.pi * ω) * ‖unruhMellinCoefficient σ ω I‖
    exact unruh_mellin_boundary_amplitude_ratio σ ω
  · exact rindler_number_law x hx
end Coelestis.QuantumFieldTheory
