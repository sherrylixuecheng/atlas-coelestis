import CoelestisStatements.QuantumFieldTheory.UnruhDoublePoleJump
import CoelestisStatements.QuantumFieldTheory.UnruhRapidityPoleSubtraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Distributional jump of the accelerated rapidity kernel (QF-24)

For the prescribed four-dimensional massless scalar two-point kernel in
rapidity coordinates, subtract the inverse-square pole. The remaining
function extends continuously across the real axis, so its two regulated
pairings have the same limit for compactly supported C¹ test functions.
The pure inverse-square pole supplies the derivative of the Dirac delta.

This result concerns the difference of regulated boundary pairings. The
separate edge distributions, the normalization in proper time, and the
wedge-algebra KMS claim are outside its scope. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.QuantumFieldTheory

theorem unruh_rapidity_kernel_jump (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hCompact : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : ℝ,
      (unruhRapidityKernel ((x : ℂ) + (ε : ℂ) * Complex.I) -
        unruhRapidityKernel ((x : ℂ) - (ε : ℂ) * Complex.I)) * (φ x : ℂ))
      (𝓝[>] 0) (𝓝 ((↑(-2 * Real.pi * deriv φ 0) : ℂ) * Complex.I)) := by
  sorry

end Coelestis.QuantumFieldTheory
