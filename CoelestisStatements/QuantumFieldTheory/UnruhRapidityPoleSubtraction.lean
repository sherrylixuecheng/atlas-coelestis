import Mathlib
import CoelestisStatements.QuantumFieldTheory.UnruhAcceleratedTwoPointStrip

/-!
# QF-24 · Subtraction of the accelerated vacuum double pole

The even part of the inverse-interval kernel remaining after subtraction
of the universal inverse-square pole is holomorphic through coincident
rapidity. An odd exponential difference provides an analytic factor with
unit value at the origin. Two divided differences then remove the pole.
Pairing the inverse-square term with test functions is a separate step.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.QuantumFieldTheory

/-- The singular part is exactly (1/z^2) and has no simple pole. -/
theorem unruh_rapidity_holomorphic_remainder :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → unruhRapidityKernel z = 1 / z ^ 2 + R z := by
  sorry

end Coelestis.QuantumFieldTheory
