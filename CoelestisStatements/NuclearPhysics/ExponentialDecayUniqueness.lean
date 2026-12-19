import Englib.Resources.Nuclear.DecayHeat
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Uniqueness for constant-rate decay (NP-24)

For a scalar population differentiable at every real time, an integrating factor gets rid of
the constant rate. The resulting product has zero derivative and is pinned down by its value at
time zero. The result covers the deterministic one-species model; the rate may be any real
constant, with positive rates giving physical decay.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

/-- Every solution of the constant-rate decay equation takes its exponential value. -/
theorem exponential_decay_eq (rate : ℝ) (N : ℝ → ℝ)
    (hODE : ∀ t, HasDerivAt N (-rate * N t) t) (t : ℝ) :
    N t = N 0 * Real.exp (-rate * t) := by
  sorry

/-- With an initial population fixed at time zero, the global scalar IVP has exactly one solution. -/
theorem exponential_decay_existsUnique (rate N₀ : ℝ) :
    ∃! N : ℝ → ℝ, N 0 = N₀ ∧ ∀ t, HasDerivAt N (-rate * N t) t := by
  sorry

end Coelestis.NuclearPhysics
