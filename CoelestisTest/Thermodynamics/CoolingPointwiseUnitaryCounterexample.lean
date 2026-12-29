import Coelestis.Thermodynamics.CoolingPointwiseUnitaryCounterexample
/-!
# TH-50.1 · Zero-frequency checks for the countable unitary protocol

A witness protocol sends the first two input modes to the next modes in its symbol at zero.
The first output row is identically zero.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.Thermodynamics

example : ∃ (ν : Measure ℝ) (_ : SFinite ν) (A : ℝ → Matrix ℕ ℕ ℂ),
    (∃ U : lp (fun _ : ℕ => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => MoWeightL2) 2,
      ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) ∧
    (∀ x, moMeasSymbol ν (fun t => A t 0 x) 0 = 0) ∧
    moMeasSymbol ν (fun t => A t 1 0) 0 = 1 ∧
    moMeasSymbol ν (fun t => A t 2 1) 0 = 1 := by
  obtain ⟨ν, hν, A, _, hU, hShift, _⟩ := mo_meas_lp_unitary_pointwise_counterexample
  refine ⟨ν, hν, A, hU, ?_, ?_, ?_⟩
  · intro x
    simp only [hShift, Nat.zero_ne_add_one, ite_false]
  · simp [hShift]
  · simp [hShift]

end Coelestis.Thermodynamics
