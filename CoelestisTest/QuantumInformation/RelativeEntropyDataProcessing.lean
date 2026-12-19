import CoelestisStatements.QuantumInformation.RelativeEntropyDataProcessing

/-! QI-123 · The identity channel satisfies the hypotheses; known answers for the operator sum and
for `D(ρ ‖ ρ)`. -/

set_option autoImplicit false
open ContinuousLinearMap
namespace Coelestis.QuantumInformation

/-- The one-element Kraus family `{1}` is complete. -/
theorem identityKraus_complete {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] :
    ∑ _k : Unit, (1 : E →L[ℂ] E).adjoint ∘L (1 : E →L[ℂ] E) = 1 := by
  simp only [Finset.univ_unique, Finset.sum_singleton, ContinuousLinearMap.adjoint_one]
  first
  | rfl
  | (ext x; simp)

/-- Known answer: the identity channel returns its input. -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [CompleteSpace E] (ρ : E →L[ℂ] E) :
    krausSumₗ (fun _ : Unit => (1 : E →L[ℂ] E)) ρ = ρ := by
  ext x
  simp [krausSumₗ_apply, ContinuousLinearMap.adjoint_one]

/-- Known answer: `D(ρ ‖ ρ) = 0`. -/
example : quantumRelativeEntropy (1 : ℂ →L[ℂ] ℂ) 1 = 0 :=
  quantumRelativeEntropy_self _

/-- Witness: full-rank inputs and a complete Kraus family exist together (identity channel on
`ℂ`, `ρ = σ = 1`), so the main theorem applies non-vacuously. -/
example :
    quantumRelativeEntropy (krausSumₗ (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ)) 1)
        (krausSumₗ (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ)) 1) ≤
      quantumRelativeEntropy (1 : ℂ →L[ℂ] ℂ) 1 :=
  quantumRelativeEntropy_krausSum_le (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ)) identityKraus_complete
    isStrictlyPositive_one isStrictlyPositive_one

/-- Witness for the support-condition form: a full-rank `σ` dominates the support of `ρ = 0`. -/
example :
    (krausSumₗ (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ)) 0).HasSupportLE
      (krausSumₗ (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ)) 1) :=
  krausSum_hasSupportLE (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ)) identityKraus_complete
    (nonneg_iff_isPositive.mp (isStrictlyPositive_one (A := ℂ →L[ℂ] ℂ)).nonneg)
    (HasSupportLE.of_isStrictlyPositive isStrictlyPositive_one)

end Coelestis.QuantumInformation
