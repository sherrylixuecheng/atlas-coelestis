import Mathlib

/-!
# QF-143 · Boundary values of the Rindler Mellin coefficient (part of QF-24)

For positive real damping, the Mellin integral equals the Gamma coefficient
times a complex power. The same analytic expression has boundary values
at the two imaginary damping directions. Their magnitudes differ by the
factor exp(−π ω), with ω the dimensionless Rindler frequency. These are
boundary values of the analytic expression selected on real damping.
Identification with field-mode amplitudes and the complex damping
integral requires additional mode analysis.
-/

set_option autoImplicit false

open Complex MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Mellin coefficient on the logarithm branch slit along the negative real axis. -/
noncomputable def unruhMellinCoefficient (σ ω : ℝ) (z : ℂ) : ℂ :=
  z ^ (-(σ : ℂ) - (ω : ℂ) * I) * Complex.Gamma ((σ : ℂ) + (ω : ℂ) * I)

/-- The same coefficient agrees with its positive-real damping integral. -/
theorem unruh_mellin_real_damping (σ ω r : ℝ) (hσ : 0 < σ) (hr : 0 < r) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((σ : ℂ) + (ω : ℂ) * I - 1) *
      Complex.exp (-((r * t : ℝ) : ℂ))) = unruhMellinCoefficient σ ω r := by
  sorry
/-- Regulating along the positive real direction converges to each
imaginary-axis value of the principal Mellin expression. -/
theorem unruh_mellin_imaginary_boundary (σ ω : ℝ) (z : ℂ) (hz : z.im ≠ 0) :
    Tendsto (fun ε : ℝ => unruhMellinCoefficient σ ω ((ε : ℂ) + z)) (𝓝[>] 0)
      (𝓝 (unruhMellinCoefficient σ ω z)) := by
  sorry
/-- The vacuum thermal ratio is the relative magnitude of the lower and
upper imaginary-axis continuations. The common Gamma factor cancels. -/
theorem unruh_mellin_boundary_amplitude_ratio (σ ω : ℝ) :
    ‖unruhMellinCoefficient σ ω (-I)‖ =
      Real.exp (-Real.pi * ω) * ‖unruhMellinCoefficient σ ω I‖ := by
  sorry
end Coelestis.QuantumFieldTheory
