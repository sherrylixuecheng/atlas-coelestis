import Coelestis.RateTheory.InstantonMonodromyDerivative

/-!
# Tests for the `ε`-derivative of the monodromy trace (RT-13)

* Known answer: for the free particle (`m = 1`, `W = 0`, `u = 1`, `v = τ`) on `[0, 1]`,
  `monodromyTraceDeriv = 1` (indeed `tr M_ε(L) = 2 cosh(√ε L) = 2 + ε L² + O(ε²)`).
* Non-vacuity: solution families for `W(τ) = τ² + ε` exist for every `ε`, so the hypotheses of
  `monodromy_trace_hasDerivAt` can hold together; its conclusion is instantiated for them.
-/

set_option autoImplicit false

open Filter Topology Matrix

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

theorem free_monodromyTraceDeriv :
    monodromyTraceDeriv 1 1 (fun _ => 1) (fun _ => 0) (fun t => t) (fun _ => 1) = 1 := by
  simp only [monodromyTraceDeriv, variationSol, variationSol', div_one, mul_one, one_mul,
    zero_mul, sub_zero]
  rw [sub_add_cancel]
  simp

/-- Non-vacuity: families of fundamental solutions for `W(τ) = τ²` and the derivative. -/
theorem quadratic_monodromy_derivative :
    ∃ uF u'F vF v'F : ℝ → ℝ → ℝ, ∃ D : ℝ,
      HasDerivAt (fun ε => (monodromy (uF ε) (u'F ε) (vF ε) (v'F ε) 1).trace) D 0 := by
  have hU := fun ε : ℝ =>
    jacobi_solution_exists 1 (fun s => s ^ 2 + ε) one_pos (by fun_prop) 1 0
  have hV := fun ε : ℝ =>
    jacobi_solution_exists 1 (fun s => s ^ 2 + ε) one_pos (by fun_prop) 0 1
  choose uF u'F hu hu' hu0 hu'0 using hU
  choose vF v'F hv hv' hv0 hv'0 using hV
  exact ⟨uF, u'F, vF, v'F, _, monodromy_trace_hasDerivAt 1 1 (fun s => s ^ 2) one_pos one_pos
    (by fun_prop) uF u'F vF v'F hu hu' hu0 hu'0 hv hv' hv0 hv'0⟩

end CoelestisTest.RateTheory
