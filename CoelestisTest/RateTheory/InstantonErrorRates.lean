import Coelestis.RateTheory.InstantonErrorRates

/-!
# Tests for the explicit discretisation rates (RT-13)

* Known answer: one Störmer step with `W = 0` from `(0, 1)` gives `2`.
* Non-vacuity: `stormer_rate` for the free solution `y(τ) = τ`, `W = 0` (Lipschitz constant `0`).
-/

set_option autoImplicit false

open Set

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

theorem stormer_free_known : stormer 1 1 (fun _ => 0) 0 1 2 = 2 := by
  simp [stormer]

/-- Non-vacuity: a rate for `y(τ) = τ` with `W = 0`. -/
theorem free_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      |stormer (1 / (N + 1)) 1 (fun _ => 0) ((fun t : ℝ => t) 0)
          ((fun t : ℝ => t) 0 + 1 / (N + 1) * (fun _ : ℝ => (1 : ℝ)) 0) (N + 1) -
          (fun t : ℝ => t) 1| ≤ C * (1 / (N + 1)) ∧
        |(stormer (1 / (N + 1)) 1 (fun _ => 0) ((fun t : ℝ => t) 0)
            ((fun t : ℝ => t) 0 + 1 / (N + 1) * (fun _ : ℝ => (1 : ℝ)) 0) (N + 2) -
          stormer (1 / (N + 1)) 1 (fun _ => 0) ((fun t : ℝ => t) 0)
            ((fun t : ℝ => t) 0 + 1 / (N + 1) * (fun _ : ℝ => (1 : ℝ)) 0) (N + 1)) / (1 / (N + 1)) -
          (fun _ : ℝ => (1 : ℝ)) 1| ≤ C * (1 / (N + 1)) :=
  stormer_rate 1 1 0 (fun _ => 0) (fun t => t) (fun _ => 1) one_pos one_pos continuous_const
    (fun t => hasDerivAt_id t)
    (fun t => by simpa using hasDerivAt_const t (1 : ℝ))
    (fun s _ t _ => by simp)

end CoelestisTest.RateTheory
