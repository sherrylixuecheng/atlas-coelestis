import Mathlib

/-!
# Derivative seminorms on Schwartz space (QD-13)

For complex Schwartz functions on the real line, the weighted seminorm at
order n + 1 is bounded by the order n seminorm of the derivative.
The pointwise bound follows by identifying iterated Fréchet derivatives
with ordinary derivatives in one dimension.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open SchwartzMap

lemma schwartz_seminorm_succ_le (k n : ℕ) (f : 𝓢(ℝ, ℂ)) :
    SchwartzMap.seminorm ℂ k (n + 1) f ≤ SchwartzMap.seminorm ℂ k n (derivCLM ℂ ℂ f) := by
  refine seminorm_le_bound ℂ k (n + 1) f (apply_nonneg _ _) fun x => ?_
  have h := le_seminorm ℂ k n (derivCLM ℂ ℂ f) x
  have hfun : ((derivCLM ℂ ℂ f : 𝓢(ℝ, ℂ)) : ℝ → ℂ) = deriv f :=
    funext fun y => by simp [derivCLM_apply]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hfun, ← iteratedDeriv_succ'] at h
  rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv]

end Coelestis.QuantumDynamics
