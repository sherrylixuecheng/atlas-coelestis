import Coelestis.Embedding.FrozenDensityEuler
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity

/-!
# Tests for EM-08 · a one-dimensional quadratic instance

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Embedding

open Coelestis.Embedding

/-- With no number constraint, `Ts x = x²`, `G = 0` and environment `0`, the minimum at `0`
satisfies the Euler equation. -/
example : ∃ μ : ℝ, ∀ η : ℝ, (0 : ℝ →ₗ[ℝ] ℝ) η +
    ((0 : ℝ →ₗ[ℝ] ℝ) η - (0 : ℝ →ₗ[ℝ] ℝ) η) + (0 : ℝ →ₗ[ℝ] ℝ) η =
      μ * (0 : ℝ →ₗ[ℝ] ℝ) η := by
  have hD : ∀ η : ℝ, HasDerivAt (fun t : ℝ => (0 + t * η) ^ 2) 0 0 := by
    intro η
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const η).pow 2
    change HasDerivAt (fun t : ℝ => (t * η) ^ 2)
      ((2 : ℝ) * ((0 : ℝ) * η) ^ (2 - 1 : ℕ) * (1 * η)) 0 at h
    simpa using h
  refine frozen_density_euler (fun x : ℝ => x ^ 2) (fun _ => 0) 0 0 0 0 0 0 ?_ ?_ ?_ ?_
  · intro η _
    simpa using hD η
  · intro η _
    simpa using hD η
  · intro η _
    simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · intro η _
    refine Filter.Eventually.of_forall fun t => ?_
    simp [frozenEmbeddingEnergy, nonadditive]
    positivity

end CoelestisTest.Embedding
