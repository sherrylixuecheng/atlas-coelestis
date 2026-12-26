import Coelestis.ClassicalMechanics.PendulumLibrationPeriod

/-!
Tests for `Coelestis.ClassicalMechanics.PendulumLibrationPeriod` (catalogue id CM-17).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics.Test

open Coelestis.ClassicalMechanics

/-- Non-vacuity: a 60 degree libration, `k = sin 30° = 1/2`, unit frequency. -/
example : ∃ θ v : ℝ → ℝ, (∀ t, HasDerivAt θ (v t) t) ∧ θ 0 = 0 ∧ v 0 = 1 := by
  obtain ⟨θ, v, hθ, -, h0, hv, -⟩ :=
    pendulum_libration_exact_period (ω := 1) (k := 1 / 2) one_pos (by norm_num) (by norm_num)
  exact ⟨θ, v, hθ, h0, by rw [hv]; norm_num⟩

/-- Known answer: at zero modulus the clock rate is one, the harmonic limit. -/
example (φ : ℝ) : pendulumClockRate 0 φ = 1 := by
  simp [pendulumClockRate]

end Coelestis.ClassicalMechanics.Test
