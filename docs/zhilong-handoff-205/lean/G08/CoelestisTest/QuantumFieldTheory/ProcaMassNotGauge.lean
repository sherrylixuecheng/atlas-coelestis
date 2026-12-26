import Coelestis.QuantumFieldTheory.ProcaMassNotGauge

/-! Tests for QF-18. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Unit mass: some smooth gauge change alters the density. -/
example : ¬ ∀ A χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) A → ContDiff ℝ (⊤ : ℕ∞) χ → ∀ x,
    (1 : ℝ) ^ 2 * (A x + deriv χ x) ^ 2 = 1 ^ 2 * A x ^ 2 := fun h =>
  one_ne_zero ((proca_mass_gauge_invariant_iff 1).1 h)

end Coelestis.QuantumFieldTheory
