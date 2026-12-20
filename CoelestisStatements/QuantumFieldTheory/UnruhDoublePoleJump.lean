import Mathlib

/-!
# QF-24 · Distributional jump of the rapidity double pole

In rapidity units the universal coincidence singularity is z⁻². The
upper-minus-lower regulated jump converges to 2πi times the derivative of
the Dirac delta, acting as −2πi times the derivative of a compactly
supported test function at zero. Separate edge values, the regular part
of the accelerated kernel and wedge KMS require further arguments.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- Distributional upper-minus-lower jump of the inverse-square rapidity pole. -/
theorem unruh_double_pole_jump (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hCompact : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ,
      ((((x : ℂ) + (ε : ℂ) * Complex.I)⁻¹) ^ 2 -
        (((x : ℂ) - (ε : ℂ) * Complex.I)⁻¹) ^ 2) * (φ x : ℂ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi * deriv φ 0) : ℂ) * Complex.I)) := by
  sorry

end Coelestis.QuantumFieldTheory
