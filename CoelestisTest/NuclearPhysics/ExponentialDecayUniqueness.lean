import Coelestis.NuclearPhysics.ExponentialDecayUniqueness

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

example : ∃! N : ℝ → ℝ, N 0 = 2 ∧ ∀ t, HasDerivAt N (-1 * N t) t :=
  exponential_decay_existsUnique 1 2

/-- Non-unit decay constant `λ = 3`, initial population `N₀ = 5`. -/
example : ∃! N : ℝ → ℝ, N 0 = 5 ∧ ∀ t, HasDerivAt N (-3 * N t) t :=
  exponential_decay_existsUnique 3 5

/-- Known answer: any solution with `λ = 3`, `N(0) = 5` is halved at the half-life `log 2 / 3`. -/
example (N : ℝ → ℝ) (h0 : N 0 = 5) (hODE : ∀ t, HasDerivAt N (-3 * N t) t) :
    N (Real.log 2 / 3) = 5 / 2 := by
  rw [exponential_decay_eq 3 N hODE, h0,
    show -(3 : ℝ) * (Real.log 2 / 3) = -Real.log 2 by ring, Real.exp_neg,
    Real.exp_log (by norm_num)]
  norm_num

end Coelestis.NuclearPhysics
