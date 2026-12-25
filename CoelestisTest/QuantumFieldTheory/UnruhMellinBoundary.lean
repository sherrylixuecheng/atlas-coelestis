import Coelestis.QuantumFieldTheory.UnruhMellinBoundary

/-! Tests for the boundary values of the Rindler Mellin coefficient (QF-143). -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Complex MeasureTheory Set Filter
open scoped Topology

/-- Known answer: at `σ = 1`, `ω = 0`, real damping `z = 2` the coefficient is
`2⁻¹ · Γ(1) = 1/2` (the Laplace transform `∫₀^∞ e^{-2t} dt`). -/
example : unruhMellinCoefficient 1 0 2 = 1 / 2 := by
  simp [unruhMellinCoefficient, Complex.cpow_neg_one]

/-- Witness of the real-damping identity at nonzero frequency `ω = 1`, `σ = 1`,
damping `r = 2`; combined with the known answer above at `ω = 0` it gives
`∫₀^∞ e^{-2t} dt = 1/2`. -/
example : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (((1 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * I - 1) *
      Complex.exp (-(((2 : ℝ) * t : ℝ) : ℂ))) = unruhMellinCoefficient 1 1 (2 : ℝ) :=
  unruh_mellin_real_damping 1 1 2 one_pos two_pos

example : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I - 1) *
      Complex.exp (-(((2 : ℝ) * t : ℝ) : ℂ))) = 1 / 2 := by
  rw [unruh_mellin_real_damping 1 0 2 one_pos two_pos]
  simp [unruhMellinCoefficient, Complex.cpow_neg_one]

/-- Witness of the imaginary-axis boundary limit at `z = i`, `ω = 1`. -/
example : Tendsto (fun ε : ℝ => unruhMellinCoefficient 1 1 ((ε : ℂ) + I)) (𝓝[>] 0)
    (𝓝 (unruhMellinCoefficient 1 1 I)) :=
  unruh_mellin_imaginary_boundary 1 1 I (by simp)

/-- Known answer for the power factor at `z = i`, `σ = ω = 1`:
`‖i^{-1-i}‖ = |i|^{-1} / exp(arg i · (-1)) = exp(π/2)`. -/
example : ‖(I : ℂ) ^ (-((1 : ℝ) : ℂ) - ((1 : ℝ) : ℂ) * I)‖ = Real.exp (Real.pi / 2) := by
  rw [Complex.norm_cpow_of_ne_zero I_ne_zero, Complex.arg_I]
  simp [Real.exp_neg]

/-- Witness of the thermal amplitude ratio at nonzero frequency `ω = 1`, where the
ratio is the nontrivial Boltzmann factor `exp(-π)`. -/
example : ‖unruhMellinCoefficient 1 1 (-I)‖ = Real.exp (-Real.pi) * ‖unruhMellinCoefficient 1 1 I‖ := by
  simpa using unruh_mellin_boundary_amplitude_ratio 1 1

end Coelestis.QuantumFieldTheory
