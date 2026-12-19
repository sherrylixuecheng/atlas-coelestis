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
  have hFactor (s : ℝ) : HasDerivAt (fun x => Real.exp (rate * x) * N x) 0 s := by
    have hExp := (((hasDerivAt_id' s).const_mul rate).exp)
    exact (hExp.mul (hODE s)).congr_deriv (by ring)
  have hConstant := is_const_of_deriv_eq_zero
    (fun s => (hFactor s).differentiableAt) (fun s => (hFactor s).deriv) t 0
  simp only [mul_zero, Real.exp_zero, one_mul] at hConstant
  calc
    N t = (Real.exp (-rate * t) * Real.exp (rate * t)) * N t := by
      rw [← Real.exp_add, show -rate * t + rate * t = 0 by ring, Real.exp_zero, one_mul]
    _ = Real.exp (-rate * t) * (Real.exp (rate * t) * N t) := by ring
    _ = N 0 * Real.exp (-rate * t) := by rw [hConstant, mul_comm]

/-- With an initial population fixed at time zero, the global scalar IVP has exactly one solution. -/
theorem exponential_decay_existsUnique (rate N₀ : ℝ) :
    ∃! N : ℝ → ℝ, N 0 = N₀ ∧ ∀ t, HasDerivAt N (-rate * N t) t := by
  refine ⟨fun t => N₀ * Real.exp (-rate * t), ⟨by simp, ?_⟩, ?_⟩
  · exact Englib.Nuclear.hasDerivAt_decay N₀ rate
  · intro N ⟨h₀, hODE⟩
    funext t
    rw [exponential_decay_eq rate N hODE t, h₀]

end Coelestis.NuclearPhysics
