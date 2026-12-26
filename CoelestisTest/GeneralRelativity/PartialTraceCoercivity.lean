import Coelestis.GeneralRelativity.PartialTraceCoercivity

/-!
# GR-38 · Tests

Applied on `ℂ`, where the unit functional has partial trace one.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- The unit functional on `ℂ` is nonzero. -/
example : innerSL ℂ (1 : ℂ) ≠ 0 := (rank_one_partial_traces_bounded (by simp)).1

/-- The identity has two-sided bound one, so its partial traces count vectors. -/
example {n : ℕ} {e : Fin n → ℂ} (he : Orthonormal ℂ e) :
    ∑ i, ‖ContinuousLinearMap.id ℂ ℂ (e i)‖ ^ 2 = n := by
  have h := partial_trace_two_sided (ContinuousLinearMap.id ℂ ℂ) (c := 1) (d := 1)
    (fun v => by simp) (fun v => by simp) he
  linarith [h.1, h.2]

/-- Known answer: the constant orthonormal family on `ℂ` has partial trace one. -/
example : ∑ _i : Fin 1, ‖innerSL ℂ (1 : ℂ) 1‖ ^ 2 = 1 := by simp [innerSL_apply_apply]

end CoelestisTest.GeneralRelativity
