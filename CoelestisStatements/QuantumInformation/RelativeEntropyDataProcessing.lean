import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.OperatorSumDilation
import ToMathlib.Analysis.InnerProductSpace.ReducedState
import ToMathlib.Analysis.InnerProductSpace.OperatorSum
import Mathlib.Tactic

/-!
# QI-123 · Data-processing inequality for the quantum relative entropy

Uhlmann–Lindblad monotonicity: a quantum channel cannot increase the Umegaki relative entropy,
`D(Φ ρ ‖ Φ σ) ≤ D(ρ ‖ σ)`.

## Setting

* Finite-dimensional complex inner product spaces `E` (input) and `F` (output).
* `D(ρ ‖ σ) = Re Tr(ρ log ρ) − Re Tr(ρ log σ)` is AxQMLib's
  `ContinuousLinearMap.quantumRelativeEntropy`, with the operator logarithm from the continuous
  functional calculus (natural logarithm; `log 0 = 0` on a kernel). No trace normalization is
  imposed on `ρ, σ`; the inequality holds for unnormalized operators as well.
* The channel `Φ` is given in Kraus (operator-sum) form, `Φ X = ∑ₖ Kₖ X Kₖ†` (AxQMLib
  `krausSumₗ`), with a finite nonempty family `K : κ → E →L[ℂ] F` and the completeness
  (trace-preservation) relation `∑ₖ Kₖ† Kₖ = 1` as the explicit hypothesis `hComplete`. In finite
  dimension this is the same class as completely positive trace-preserving maps (Choi–Kraus,
  QI-05); the bridge from an abstract CPTP map is not part of this entry. `Nonempty κ` is automatic
  for a channel on a nontrivial space.

## Statements

* `quantumRelativeEntropy_krausSum_le` — the requested version: `ρ, σ` strictly positive (full
  rank). The outputs `Φ ρ, Φ σ` need **not** be full rank and are not assumed to be: on the output
  side the real-valued `D` is evaluated on the finite branch `supp Φρ ⊆ supp Φσ`, which is
  `krausSum_hasSupportLE`.
* `quantumRelativeEntropy_krausSum_le_of_hasSupportLE` — the same inequality for positive `ρ, σ`
  under the support condition `ker σ ≤ ker ρ` (the finite branch of `D`).
* `krausSum_hasSupportLE` — the channel preserves the support condition, so the left-hand side
  is the genuine (finite) relative entropy of the outputs.

## Not covered

The `+∞` branch (`supp ρ ⊄ supp σ`, where the inequality is trivial), infinite dimensions,
abstract CPTP maps not presented by Kraus operators, and the equality (sufficiency/Petz recovery)
case.
-/

set_option autoImplicit false
open ContinuousLinearMap
open scoped InnerProductSpace
open scoped InnerProductSpace TensorProduct

namespace Coelestis.QuantumInformation

variable {E F κ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [CompleteSpace F]
  [Fintype κ]

/-- The Stinespring isometry of a Kraus family, `V ψ = ∑ₖ Kₖ ψ ⊗ eₖ ∈ F ⊗ ℂ^κ`. -/
noncomputable def krausStinespring (K : κ → E →L[ℂ] F) :
    E →L[ℂ] F ⊗[ℂ] EuclideanSpace ℂ κ :=
  LinearMap.toContinuousLinearMap
    (LinearMap.krausDilation (EuclideanSpace.basisFun κ ℂ) fun k => (K k).toLinearMap)

/-- Formalization result · Completeness of a Kraus family makes its Stinespring dilation isometric. -/
theorem krausStinespring_isometry (K : κ → E →L[ℂ] F)
    (hComplete : ∑ k, (K k).adjoint ∘L K k = 1) :
    (krausStinespring K).adjoint ∘L krausStinespring K = 1 := by
  sorry

/-- Formalization result · Partial trace of a Stinespring conjugation equals the Kraus operator sum. -/
theorem partialTraceRight_krausStinespring_conj (K : κ → E →L[ℂ] F) (τ : E →L[ℂ] E) :
    LinearMap.partialTraceRight (EuclideanSpace.basisFun κ ℂ)
        (krausStinespring K ∘L τ ∘L (krausStinespring K).adjoint).toLinearMap =
      (krausSumₗ K τ).toLinearMap := by
  sorry

/-- Proof auxiliary · Continuous-linear-map form of the Stinespring partial-trace identity. -/
theorem toContinuousLinearMap_partialTraceRight_krausStinespring_conj (K : κ → E →L[ℂ] F)
    (τ : E →L[ℂ] E) :
    LinearMap.toContinuousLinearMap
        (LinearMap.partialTraceRight (EuclideanSpace.basisFun κ ℂ)
          ((krausStinespring K ∘L τ ∘L (krausStinespring K).adjoint :
            F ⊗[ℂ] EuclideanSpace ℂ κ →L[ℂ] F ⊗[ℂ] EuclideanSpace ℂ κ) :
            F ⊗[ℂ] EuclideanSpace ℂ κ →ₗ[ℂ] F ⊗[ℂ] EuclideanSpace ℂ κ)) =
      krausSumₗ K τ := by
  sorry

/-- A trace-preserving Kraus channel preserves the support condition `ker σ ≤ ker ρ` for
positive `σ`: the output pair stays on the finite branch of the relative entropy. -/
theorem krausSum_hasSupportLE (K : κ → E →L[ℂ] F)
    (hComplete : ∑ k, (K k).adjoint ∘L K k = 1) {ρ σ : E →L[ℂ] E}
    (hσPos : σ.IsPositive) (hSupp : ρ.HasSupportLE σ) :
    (krausSumₗ K ρ).HasSupportLE (krausSumₗ K σ) := by
  sorry

/-- **Data-processing inequality on the finite branch.** For positive `ρ, σ` with
`ker σ ≤ ker ρ` and a trace-preserving Kraus channel `Φ`, `D(Φ ρ ‖ Φ σ) ≤ D(ρ ‖ σ)`. -/
theorem quantumRelativeEntropy_krausSum_le_of_hasSupportLE [Nonempty κ] (K : κ → E →L[ℂ] F)
    (hComplete : ∑ k, (K k).adjoint ∘L K k = 1) {ρ σ : E →L[ℂ] E}
    (hρPos : ρ.IsPositive) (hσPos : σ.IsPositive) (hSupp : ρ.HasSupportLE σ) :
    quantumRelativeEntropy (krausSumₗ K ρ) (krausSumₗ K σ) ≤ quantumRelativeEntropy ρ σ := by
  sorry

/-- **Data-processing inequality for the quantum relative entropy** (full-rank inputs). For
strictly positive `ρ, σ` and a trace-preserving Kraus channel `Φ X = ∑ₖ Kₖ X Kₖ†`,
`D(Φ ρ ‖ Φ σ) ≤ D(ρ ‖ σ)`. No positivity of `Φ ρ, Φ σ` beyond what `Φ` provides is assumed. -/
theorem quantumRelativeEntropy_krausSum_le [Nonempty κ] (K : κ → E →L[ℂ] F)
    (hComplete : ∑ k, (K k).adjoint ∘L K k = 1) {ρ σ : E →L[ℂ] E}
    (hρPos : IsStrictlyPositive ρ) (hσPos : IsStrictlyPositive σ) :
    quantumRelativeEntropy (krausSumₗ K ρ) (krausSumₗ K σ) ≤ quantumRelativeEntropy ρ σ := by
  sorry

end Coelestis.QuantumInformation
