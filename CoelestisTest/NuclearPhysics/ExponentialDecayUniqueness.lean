import Coelestis.NuclearPhysics.ExponentialDecayUniqueness

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

example : ∃! N : ℝ → ℝ, N 0 = 2 ∧ ∀ t, HasDerivAt N (-1 * N t) t :=
  exponential_decay_existsUnique 1 2

example : (fun t : ℝ => 2 * Real.exp (-(1 : ℝ) * t)) 1 = 2 * Real.exp (-1) := by
  simp

end Coelestis.NuclearPhysics
