import Coelestis.RateTheory.KramersRecrossing

/-! # Tests: RT-05 (counterexample draft) · Transition-state theory is exact in Kramers' model only without friction

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory Matrix

/-- Known answer: `ω_b = 2`, `γ = 3` gives `λ = 1`, so `κ = 1/2`. -/
example : kramersReactiveFrequency 2 3 / 2 = 1 / 2 := by
  have h : (1 : ℝ) = kramersReactiveFrequency 2 3 :=
    (kramersReactiveFrequency_iff 2 3 1 (by norm_num) (by norm_num)).mp (by norm_num)
  rw [← h]

/-- Known answer: without friction the transmission factor is not below one. -/
example : ¬ kramersReactiveFrequency 2 0 / 2 < 1 := by
  rw [kramersTransmission_lt_one_iff 2 0 (by norm_num) le_rfl]
  exact lt_irrefl 0

end CoelestisTest.RateTheory
