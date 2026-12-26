import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic

import Mathlib.Tactic

/-!
# QF-18 · A photon mass term is not gauge invariant

Setting: one component of the potential along one coordinate, gauge change `A ↦ A + χ'` with `χ`
smooth. `proca_mass_gauge_invariant_iff`: the density `m² A²` is invariant under all smooth gauge
changes if and only if `m = 0`.

Proof idea: evaluate at `A = 0`, `χ(x) = x`.

Catalogue id QF-18. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- **QF-18 · Gauge invariance forbids the photon mass term.** -/
theorem proca_mass_gauge_invariant_iff (m : ℝ) :
    (∀ A χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) A → ContDiff ℝ (⊤ : ℕ∞) χ → ∀ x,
      m ^ 2 * (A x + deriv χ x) ^ 2 = m ^ 2 * A x ^ 2) ↔ m = 0 := by
  sorry

end Coelestis.QuantumFieldTheory
