import Coelestis.RateTheory.InstantonJacobiExistence

/-!
# Tests for global solutions of the Jacobi equation (RT-13)

* Known answers: `clip 1 3 = 1`, `clip 1 (−3) = −1`, `clip 2 1 = 1`; the Jacobi field of
  `m = 2`, `W = 3` at `(1, 5)` is `(5, 3/2)`.
* Non-vacuity: `jacobi_solution_exists` and `gelfand_yaglom_of_continuous` for a non-constant
  potential `W(τ) = τ²` (whose solutions are not elementary).
-/

set_option autoImplicit false

open Filter Topology Matrix

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

theorem clip_known : clip 1 3 = 1 ∧ clip 1 (-3) = -1 ∧ clip 2 1 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [clip]

theorem jacobiField_known : jacobiField 2 (fun _ => 3) 0 (1, 5) = (5, 3 / 2) := by
  simp [jacobiField]

/-- Non-vacuity: a solution for `W(τ) = τ²` with data `(0, 1)`. -/
theorem quadratic_potential_solution :
    ∃ y y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
      (∀ t, HasDerivAt y' ((fun s : ℝ => s ^ 2) t * y t / 1) t) ∧ y 0 = 0 ∧ y' 0 = 1 :=
  jacobi_solution_exists 1 (fun s => s ^ 2) one_pos (continuous_pow 2) 0 1

/-- Non-vacuity: the Gel'fand–Yaglom limit for `W(τ) = τ²` with the solution constructed. -/
theorem quadratic_potential_gelfand_yaglom :
    ∃ y y' : ℝ → ℝ, (∀ t, HasDerivAt y (y' t) t) ∧
      (∀ t, HasDerivAt y' ((fun s : ℝ => s ^ 2) t * y t / 1) t) ∧ y 0 = 0 ∧ y' 0 = 1 ∧
      Tendsto (fun N : ℕ => (jacobiMatrix N 1 (1 / (N + 1)) (fun s => s ^ 2)).det /
        (jacobiMatrix N 1 (1 / (N + 1)) (fun _ => 0)).det) atTop (𝓝 (y 1 / 1)) :=
  gelfand_yaglom_of_continuous 1 1 (fun s => s ^ 2) one_pos one_pos (continuous_pow 2)

end CoelestisTest.RateTheory
