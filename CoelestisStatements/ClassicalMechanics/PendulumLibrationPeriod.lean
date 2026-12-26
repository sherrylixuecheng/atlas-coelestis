import Physlib.Mathematics.SpecialFunctions.EllipticIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-!
# Exact period of the librating pendulum (CM-17)

Theory. Simple pendulum `θ'' = -ω² sin θ` with `ω² = g / ℓ`. Librations of amplitude
`θ₀ ∈ (0, π)` are labelled by the modulus `k = sin (θ₀ / 2) ∈ (0, 1)`.

Main result (`pendulum_libration_exact_period`). For `ω > 0` and `0 < k < 1` there is a globally
defined motion through the bottom with angular velocity `2 k ω`. It reaches the turning angle
`2 arcsin k` with zero velocity at time `K(k²) / ω`, and its least positive period is exactly
`4 K(k²) / ω`, where `K` is physlib's `Real.completeEllipticK` (parameter convention `m = k²`).
With `ω = √(g / ℓ)` this is `SimplePendulum.periodFormula θ₀`.

Proof sketch. The clock `F(φ) = ∫₀^φ (1 - k² sin²)^(-1/2)` is an increasing bijection of `ℝ` with
`F(φ + 2π) = F(φ) + 4K`. Put `u(t) = F⁻¹(ω t)` and `θ = 2 arcsin (k sin u)`. Then
`θ' = 2 k ω cos u`, `θ'' = -ω² sin θ`. A period `T` satisfies `θ'(T) = θ'(0)`, so `cos u(T) = 1`
and `u(T)` is a positive multiple of `2π`.

Not covered here: uniqueness of the motion (physlib `equationOfMotion_unique`), rotations
(`k > 1`), the separatrix (CM-42), the transfer to physlib's `EuclideanSpace` lift.

Catalogue id: CM-17. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set Filter Topology MeasureTheory

/-- Clock rate `dt/dφ` (in units of `1/ω`) of the pendulum phase. -/
noncomputable def pendulumClockRate (k φ : ℝ) : ℝ :=
  (1 - k ^ 2 * Real.sin φ ^ 2) ^ (-(1 / 2 : ℝ))

/-- Incomplete elliptic integral of the first kind. -/
noncomputable def pendulumClock (k φ : ℝ) : ℝ :=
  ∫ ψ in (0 : ℝ)..φ, pendulumClockRate k ψ

/-- **Exact libration period.** The motion through the bottom with angular velocity `2 k ω`
exists for all time, turns at `2 arcsin k` after `K(k²)/ω`, and has least period `4 K(k²)/ω`. -/
theorem pendulum_libration_exact_period {ω k : ℝ} (hω : 0 < ω) (hk0 : 0 < k) (hk1 : k < 1) :
    ∃ θ v : ℝ → ℝ,
      (∀ t, HasDerivAt θ (v t) t) ∧
      (∀ t, HasDerivAt v (-(ω ^ 2 * Real.sin (θ t))) t) ∧
      θ 0 = 0 ∧ v 0 = 2 * k * ω ∧
      θ (Real.completeEllipticK (k ^ 2) / ω) = 2 * Real.arcsin k ∧
      v (Real.completeEllipticK (k ^ 2) / ω) = 0 ∧
      IsLeast {T : ℝ | 0 < T ∧ ∀ t, θ (t + T) = θ t}
        (4 * Real.completeEllipticK (k ^ 2) / ω) := by
  sorry

end Coelestis.ClassicalMechanics
