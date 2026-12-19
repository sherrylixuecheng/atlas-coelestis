import ClassicalMechanics.Routh
import Mathlib.Tactic

/-!
# CM-24 · Reconstruction for a constant cyclic inertia

For a cyclic coordinate with momentum p = m y', m ≠ 0, the momentum
equation has a unique velocity. The cyclic coordinate is affine in time,
with its additive constant fixed by the initial position. This is the
constant-inertia case of reconstruction. It does not establish general
Hessian inversion or reconstruction for state-dependent cyclic inertia.
-/
namespace Coelestis.ClassicalMechanics

/-- For nonzero constant inertia the momentum equation determines a unique velocity. -/
theorem cyclic_quadratic_velocity (m p v : ℝ) (hm : m ≠ 0) :
    m * v = p ↔ v = p / m := by
  sorry

/-- Integrating the constant cyclic velocity gives the unique differentiable
coordinate with prescribed initial value on the real line. -/
theorem cyclic_quadratic_reconstruction (m p y₀ : ℝ) (hm : m ≠ 0)
    (y : ℝ → ℝ) (hy : ∀ t, HasDerivAt y (p / m) t) (h₀ : y 0 = y₀) :
    ∀ t, y t = y₀ + (p / m) * t := by
  sorry

end Coelestis.ClassicalMechanics
