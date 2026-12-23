import Coelestis.QuantumInformation.RelativeEntropyDataProcessing

/-! QI-123 · The identity channel satisfies the hypotheses; known answers for the operator sum,
for `D(ρ ‖ ρ)` and for the Stinespring isometry of the identity channel. -/

set_option autoImplicit false
open ContinuousLinearMap
namespace Coelestis.QuantumInformation

/-- The one-element Kraus family `{1}` is complete. -/
private theorem identityKraus_complete {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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

/-- Known answer: the Stinespring dilation of the identity channel on `ℂ` is an isometry,
`V† V = 1`. -/
example :
    (krausStinespring (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ))).adjoint ∘L
        krausStinespring (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ)) = 1 :=
  krausStinespring_isometry (fun _ : Unit => (1 : ℂ →L[ℂ] ℂ)) identityKraus_complete

/-- A two-element Kraus family with amplitudes `3/5`, `4/5` is complete. -/
private theorem scalarKraus_complete :
    ∑ k : Fin 2, (![(3 / 5 : ℂ) • (1 : ℂ →L[ℂ] ℂ), (4 / 5 : ℂ) • 1] k).adjoint ∘L
      (![(3 / 5 : ℂ) • (1 : ℂ →L[ℂ] ℂ), (4 / 5 : ℂ) • 1] k) = 1 := by
  ext
  simp [Fin.sum_univ_two, map_smulₛₗ, ContinuousLinearMap.adjoint_one, map_div₀, map_ofNat]
  norm_num

/-- Known answer: the two-outcome Stinespring dilation `ℂ → ℂ ⊗ ℂ²` is an isometry. -/
example :
    (krausStinespring ![(3 / 5 : ℂ) • (1 : ℂ →L[ℂ] ℂ), (4 / 5 : ℂ) • 1]).adjoint ∘L
        krausStinespring ![(3 / 5 : ℂ) • (1 : ℂ →L[ℂ] ℂ), (4 / 5 : ℂ) • 1] = 1 :=
  krausStinespring_isometry _ scalarKraus_complete

/-- Data processing through the two-element family (main theorem with this family). -/
example :
    quantumRelativeEntropy
        (krausSumₗ ![(3 / 5 : ℂ) • (1 : ℂ →L[ℂ] ℂ), (4 / 5 : ℂ) • 1] 1)
        (krausSumₗ ![(3 / 5 : ℂ) • (1 : ℂ →L[ℂ] ℂ), (4 / 5 : ℂ) • 1] 1) ≤
      quantumRelativeEntropy (1 : ℂ →L[ℂ] ℂ) 1 :=
  quantumRelativeEntropy_krausSum_le _ scalarKraus_complete isStrictlyPositive_one
    isStrictlyPositive_one

end Coelestis.QuantumInformation
