import CoelestisStatements.Thermodynamics.CoolingCountableUnitary
/-!
# TH-50.1 · A unitary countable weight protocol with a nonunitary symbol at zero

The almost-everywhere symbol equivalence in TH-35 cannot be strengthened to all frequencies.
For a countable index set and an s-finite displacement measure with integrable entries,
there is a unitary protocol whose symbol at zero is the unilateral shift.
The construction uses trigonometric polynomials obtained from plane rotations. The columns
are orthonormal at every frequency, and the rows are orthonormal away from a countable set.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.Thermodynamics

/-- Even with an onto protocol and integrable matrix entries, the zero-frequency matrix
can be the unilateral shift, which has no unitary realization on `ℓ²(ℕ)`. -/
theorem mo_meas_lp_unitary_pointwise_counterexample :
    ∃ (ν : Measure ℝ) (_ : SFinite ν) (A : ℝ → Matrix ℕ ℕ ℂ),
      (∀ y x, Integrable (fun t => A t y x) ν) ∧
      (∃ U : lp (fun _ : ℕ => MoWeightL2) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => MoWeightL2) 2,
        ∀ x ψ y, U (lp.single 2 x ψ) y = moMeasApply ν (fun t => A t y x) ψ) ∧
      (∀ y x, moMeasSymbol ν (fun t => A t y x) 0 = if y = x + 1 then 1 else 0) ∧
      ¬ (∃ v : lp (fun _ : ℕ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2,
        ∀ y x, v (lp.single 2 x 1) y = moMeasSymbol ν (fun t => A t y x) 0) := by
  sorry

end Coelestis.Thermodynamics
