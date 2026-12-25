import Coelestis.RateTheory.InstantonPrimedLimit

/-!
# Tests for the exchange of the bead and `ε → 0` limits (RT-13)

* Known answer: one step of the variational scheme with `W = 0`, source `Y = 1`, `Δ = m = 1`
  gives `stormerSrc … 2 = 1`.
* Non-vacuity: for `W(τ) = τ²` the solution families exist and `discreteTraceDeriv_tendsto`
  applies; the uniform bound `discrete_trace_sq_bound` holds for `W = 0`.
-/

set_option autoImplicit false

open Filter Topology Matrix Set

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

theorem stormerSrc_known : stormerSrc 1 1 (fun _ => 0) (fun _ => 1) 2 = 1 := by
  simp [stormerSrc]

/-- Non-vacuity: the uniform second-order bound for `W = 0`. -/
theorem free_sq_bound :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, ∀ ε : ℝ, |ε| ≤ 1 →
      |discreteTrace 1 1 (fun _ => 0) k ε - discreteTrace 1 1 (fun _ => 0) k 0 -
        ε * discreteTraceDeriv 1 1 (fun _ => 0) k| ≤ C * ε ^ 2 :=
  discrete_trace_sq_bound 1 1 (fun _ => 0) 0 one_pos one_pos le_rfl (fun t _ => by simp)

/-- Non-vacuity: the exchange of limits for `W(τ) = τ²`. -/
theorem quadratic_exchange :
    ∃ D : ℝ, Tendsto (discreteTraceDeriv 1 1 (fun s => s ^ 2)) atTop (𝓝 D) := by
  have hU := fun ε : ℝ =>
    jacobi_solution_exists 1 (fun s => s ^ 2 + ε) one_pos (by fun_prop) 1 0
  have hV := fun ε : ℝ =>
    jacobi_solution_exists 1 (fun s => s ^ 2 + ε) one_pos (by fun_prop) 0 1
  choose uF u'F hu hu' hu0 hu'0 using hU
  choose vF v'F hv hv' hv0 hv'0 using hV
  exact ⟨_, discreteTraceDeriv_tendsto 1 1 (fun s => s ^ 2) one_pos one_pos (by fun_prop)
    uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0 hv'0⟩

end CoelestisTest.RateTheory
