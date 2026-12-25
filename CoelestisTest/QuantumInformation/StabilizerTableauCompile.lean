import Coelestis.QuantumInformation.StabilizerTableauCompile

/-! # QI-125.4–QI-125.6 tests

* Non-vacuity: the Bell tableau `⟨XX, ZZ⟩` and the one-qubit tableau `⟨-Z⟩` meet the
  commutation and independence hypotheses of `gk_tableau_compile` and
  `gottesmanKnill_tableauAlgorithm`.
* Known answers, computed by evaluating the algorithm: for `⟨-Z⟩` the compiler emits no gate and
  reads off the label `|1⟩`; measuring `Z` then gives `-1` deterministically (Born exponent `0`),
  measuring `X` gives a fair random outcome (Born exponent `1`); for the Bell tableau the compiler
  emits a nonempty circuit within the `15 n²` bound.
-/

set_option autoImplicit false

namespace CoelestisTest.QuantumInformation.StabilizerTableauCompile

open Coelestis.QuantumInformation

/-- Labels of the Bell generators `XX` and `ZZ` (`1 = X`, `3 = Z`). -/
private def bellP : Fin 2 → Fin 2 → Fin 4 := ![![1, 1], ![3, 3]]

private theorem bell_comm : ∀ i j, gkSymp (gkBits (bellP i)) (gkBits (bellP j)) = 0 := by
  simp only [gkSymp, Fin.sum_univ_two]
  decide

private theorem bell_indep : LinearIndependent (ZMod 2) fun i => gkBits (bellP i) := by
  have h : (fun i => gkBits (bellP i)) = ![gkBits ![1, 1], gkBits ![3, 3]] := by
    funext i
    fin_cases i <;> rfl
  rw [h, LinearIndependent.pair_iff]
  decide

/-- Non-vacuity: the Bell tableau meets the hypotheses of QI-125.4. -/
example := gk_tableau_compile (fun _ => false) bellP bell_comm bell_indep

/-- Non-vacuity: and of QI-125.6. -/
example := gottesmanKnill_tableauAlgorithm (fun _ => false) bellP bell_comm bell_indep [] []

/-- Known answer: the compiled Bell circuit is nonempty and within `15 · 2²` gates. -/
example : 0 < (gkTableauCompile (fun _ => false) bellP).1.length ∧
    (gkTableauCompile (fun _ => false) bellP).1.length ≤ 60 := by
  decide

private def zP : Fin 1 → Fin 1 → Fin 4 := fun _ _ => 3

private theorem z_comm : ∀ i j, gkSymp (gkBits (zP i)) (gkBits (zP j)) = 0 := by
  simp only [gkSymp, Fin.sum_univ_one]
  decide

private theorem z_indep : LinearIndependent (ZMod 2) fun i => gkBits (zP i) := by
  rw [linearIndependent_unique_iff]
  intro h
  have h0 := congrFun h 0
  revert h0
  decide

/-- Non-vacuity: the tableau `⟨-Z⟩` meets the hypotheses of QI-125.6. -/
example := gottesmanKnill_tableauAlgorithm (fun _ => true) zP z_comm z_indep []
  [((false, fun _ => 3), false)]

/-- Known answer: for `⟨-Z⟩` no gate is emitted and the label is `|1⟩`. -/
example : (gkTableauCompile (fun _ => true) zP).1.length = 0 ∧
    (gkTableauCompile (fun _ => true) zP).2.1 0 = 1 := by
  decide

/-- Known answer: measuring `Z` on the state of `⟨-Z⟩` gives `-1` (bit `true`) with
certainty, Born exponent `0`. -/
example : (gkTableauSimulate (fun _ => true) zP [] [((false, fun _ => 3), false)]).1 = [true] ∧
    (gkTableauSimulate (fun _ => true) zP [] [((false, fun _ => 3), false)]).2.1 = 0 := by
  decide

/-- Known answer: measuring `X` on that state is a fair coin, Born exponent `1`. -/
example : (gkTableauSimulate (fun _ => true) zP [] [((false, fun _ => 1), true)]).2.1 = 1 := by
  decide

end CoelestisTest.QuantumInformation.StabilizerTableauCompile
