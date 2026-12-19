import CoelestisStatements.QuantumFieldTheory.UnruhMellinBoundary
import CoelestisStatements.QuantumFieldTheory.UnruhOccupation

/-!
# QF-24 · Abel limits of the complex-damped Rindler Mellin integrals

The integral is holomorphic in the damping parameter on the right half-plane.
A local real exponential majorant justifies differentiation. The identity
theorem extends the real-damping evaluation to that half-plane. Approaching
the two imaginary damping directions now gives actual Abel limits of
oscillatory integrals. Their ratio and canonical normalization give the
Planck law. Identification of the integrals as full field-mode overlaps is
a separate input.
-/

set_option autoImplicit false
open Complex MeasureTheory Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Mellin integral with a complex damping parameter. -/
noncomputable def unruhDampedMellin (σ ω : ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((σ : ℂ) + (ω : ℂ) * I - 1) *
    Complex.exp (-z * (t : ℂ))

/-- Right-half-plane evaluation of the actual complex-damped integral. -/
theorem unruh_mellin_complex_damping (σ ω : ℝ) (hσ : 0 < σ) (z : ℂ) (hz : 0 < z.re) :
    unruhDampedMellin σ ω z = unruhMellinCoefficient σ ω z := by
  sorry

/-- The two actual oscillatory integrals have the previously selected Abel
boundary values. -/
theorem unruh_mellin_integral_abel_limits (σ ω : ℝ) (hσ : 0 < σ) :
    Tendsto (fun ε : ℝ => unruhDampedMellin σ ω ((ε : ℂ) + I)) (𝓝[>] 0)
      (𝓝 (unruhMellinCoefficient σ ω I)) ∧
    Tendsto (fun ε : ℝ => unruhDampedMellin σ ω ((ε : ℂ) - I)) (𝓝[>] 0)
      (𝓝 (unruhMellinCoefficient σ ω (-I))) := by
  sorry

/-- A common canonical normalization of the two Abel coefficients gives the
Planck occupation. The normalization does not change their thermal ratio. -/
theorem unruh_abel_coefficients_planck (σ ω : ℝ) (hω : 0 < ω) (c : ℂ)
    (hn : ‖c * unruhMellinCoefficient σ ω I‖ ^ 2 -
      ‖c * unruhMellinCoefficient σ ω (-I)‖ ^ 2 = 1) :
    ‖c * unruhMellinCoefficient σ ω (-I)‖ ^ 2 =
      1 / (Real.exp (2 * Real.pi * ω) - 1) := by
  sorry

end Coelestis.QuantumFieldTheory
