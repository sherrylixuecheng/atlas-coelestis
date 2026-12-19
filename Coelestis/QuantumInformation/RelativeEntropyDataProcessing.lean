import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyMonotone
import ToMathlib.Analysis.InnerProductSpace.OperatorSum
import ToMathlib.Analysis.InnerProductSpace.OperatorSumDilation
import ToMathlib.Analysis.InnerProductSpace.ReducedState
import Mathlib.Tactic

/-!
# QI-123 · Data-processing inequality for the quantum relative entropy

`D(Φ ρ ‖ Φ σ) ≤ D(ρ ‖ σ)` for a trace-preserving Kraus channel `Φ X = ∑ₖ Kₖ X Kₖ†` between
finite-dimensional complex inner product spaces, with `D` AxQMLib's
`ContinuousLinearMap.quantumRelativeEntropy` (`Re Tr ρ log ρ − Re Tr ρ log σ`, natural log).
Setting, assumptions and scope are those of the statement file
`CoelestisStatements/QuantumInformation/RelativeEntropyDataProcessing.lean`.

## Proof sketch (Stinespring + partial-trace monotonicity)

1. **Stinespring.** With the standard basis `b` of `G = ℂ^κ`, the Kraus dilation
   `V ψ = ∑ₖ Kₖ ψ ⊗ bₖ` (AxQMLib `LinearMap.krausDilation`) is an isometry exactly because
   `∑ₖ Kₖ† Kₖ = 1` (`adjoint_krausDilation_comp_self_eq_id`), and
   `Tr_G (V X V†) = ∑ₖ Kₖ X Kₖ† = Φ X` (`partialTraceRight_krausDilation_conj`).
2. **Isometric invariance.** `D(V ρ V† ‖ V σ V†) = D(ρ ‖ σ)` for self-adjoint `ρ, σ`
   (`quantumRelativeEntropy_conj_isometry`; the unitary case is QI-19's conjugation lemma).
3. **Partial-trace monotonicity.** `D(Tr_G X ‖ Tr_G Y) ≤ D(X ‖ Y)` for positive `X, Y` with
   `ker Y ≤ ker X` (AxQMLib `quantumRelativeEntropy_partialTraceRight_le_of_hasSupportLE`, N&C
   Thm 11.17). Upstream proves it from Lindblad joint convexity (QI-19) and a mixed-unitary
   depolarizing twirl `{I ⊗ Uⱼ}` on the traced factor (sign-diagonal × permutation unitaries,
   N&C Ex. 11.19; the analogue of QI-39's Weyl twirl), followed by an `ε`-regularization that
   removes strict positivity.
4. `V ρ V†` and `V σ V†` are positive and satisfy the support condition
   (`HasSupportLE.conj_isometry`), although they are never full rank when `V` is not onto; this is
   why the support-condition form of step 3 is used. Full-rank `σ` gives `ker σ = ⊥`.

The output support condition `ker Φσ ≤ ker Φρ` follows from step 1, positivity and
`HasSupportLE.of_partialTraceRight`.

Catalogue id: QI-123.
-/

set_option autoImplicit false
open ContinuousLinearMap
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

/-- The Stinespring dilation of a complete Kraus family is an isometry, `V† V = 1`. -/
theorem krausStinespring_isometry (K : κ → E →L[ℂ] F)
    (hComplete : ∑ k, (K k).adjoint ∘L K k = 1) :
    (krausStinespring K).adjoint ∘L krausStinespring K = 1 := by
  have hLin := LinearMap.adjoint_krausDilation_comp_self_eq_id (EuclideanSpace.basisFun κ ℂ)
    (fun k => (K k).toLinearMap) (sum_adjoint_comp_toLinearMap_eq_id K hComplete)
  refine ContinuousLinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun hLin x
  first
  | exact hx
  | simpa [krausStinespring, ← ContinuousLinearMap.adjoint_toLinearMap] using hx

/-- Tracing out the environment of `V X V†` returns the operator sum `∑ₖ Kₖ X Kₖ†`. -/
theorem partialTraceRight_krausStinespring_conj (K : κ → E →L[ℂ] F) (τ : E →L[ℂ] E) :
    LinearMap.partialTraceRight (EuclideanSpace.basisFun κ ℂ)
        (krausStinespring K ∘L τ ∘L (krausStinespring K).adjoint).toLinearMap =
      (krausSumₗ K τ).toLinearMap := by
  have h := LinearMap.partialTraceRight_krausDilation_conj (EuclideanSpace.basisFun κ ℂ)
    (fun k => (K k).toLinearMap) τ.toLinearMap
  refine LinearMap.ext fun x => ?_
  have hx := LinearMap.congr_fun h x
  rw [LinearMap.sum_apply] at hx
  rw [krausSumₗ_apply, ContinuousLinearMap.toLinearMap_sum, LinearMap.sum_apply]
  first
  | exact hx
  | simpa [krausStinespring, ← ContinuousLinearMap.adjoint_toLinearMap] using hx

/-- The continuous-linear-map form of `partialTraceRight_krausStinespring_conj`, matching the
marginal as it appears in AxQMLib's partial-trace monotonicity. -/
theorem toContinuousLinearMap_partialTraceRight_krausStinespring_conj (K : κ → E →L[ℂ] F)
    (τ : E →L[ℂ] E) :
    LinearMap.toContinuousLinearMap
        (LinearMap.partialTraceRight (EuclideanSpace.basisFun κ ℂ)
          ((krausStinespring K ∘L τ ∘L (krausStinespring K).adjoint :
            F ⊗[ℂ] EuclideanSpace ℂ κ →L[ℂ] F ⊗[ℂ] EuclideanSpace ℂ κ) :
            F ⊗[ℂ] EuclideanSpace ℂ κ →ₗ[ℂ] F ⊗[ℂ] EuclideanSpace ℂ κ)) =
      krausSumₗ K τ := by
  refine ContinuousLinearMap.ext fun x => ?_
  exact LinearMap.congr_fun (partialTraceRight_krausStinespring_conj K τ) x

/-- A trace-preserving Kraus channel preserves the support condition `ker σ ≤ ker ρ` for
positive `σ`: the output pair stays on the finite branch of the relative entropy. -/
theorem krausSum_hasSupportLE (K : κ → E →L[ℂ] F)
    (hComplete : ∑ k, (K k).adjoint ∘L K k = 1) {ρ σ : E →L[ℂ] E}
    (hσPos : σ.IsPositive) (hSupp : ρ.HasSupportLE σ) :
    (krausSumₗ K ρ).HasSupportLE (krausSumₗ K σ) := by
  have hV := krausStinespring_isometry K hComplete
  have hσV : 0 ≤ krausStinespring K ∘L σ ∘L (krausStinespring K).adjoint :=
    nonneg_iff_isPositive.mpr (hσPos.conj_adjoint (krausStinespring K))
  exact HasSupportLE.of_partialTraceRight hσV (hSupp.conj_isometry hV)
    (EuclideanSpace.basisFun κ ℂ) (partialTraceRight_krausStinespring_conj K ρ)
    (partialTraceRight_krausStinespring_conj K σ)

/-- **Data-processing inequality on the finite branch.** For positive `ρ, σ` with
`ker σ ≤ ker ρ` and a trace-preserving Kraus channel `Φ`, `D(Φ ρ ‖ Φ σ) ≤ D(ρ ‖ σ)`. -/
theorem quantumRelativeEntropy_krausSum_le_of_hasSupportLE [Nonempty κ] (K : κ → E →L[ℂ] F)
    (hComplete : ∑ k, (K k).adjoint ∘L K k = 1) {ρ σ : E →L[ℂ] E}
    (hρPos : ρ.IsPositive) (hσPos : σ.IsPositive) (hSupp : ρ.HasSupportLE σ) :
    quantumRelativeEntropy (krausSumₗ K ρ) (krausSumₗ K σ) ≤ quantumRelativeEntropy ρ σ := by
  haveI : IsScalarTower ℝ ℂ (E →L[ℂ] E) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ℝ ℂ
      ((F ⊗[ℂ] EuclideanSpace ℂ κ) →L[ℂ] (F ⊗[ℂ] EuclideanSpace ℂ κ)) :=
    ⟨fun r c T => by
      ext x
      exact smul_assoc r c (T x)⟩
  have hV : (krausStinespring K).adjoint ∘L krausStinespring K = 1 :=
    krausStinespring_isometry K hComplete
  have hρV : (krausStinespring K ∘L ρ ∘L (krausStinespring K).adjoint).IsPositive :=
    hρPos.conj_adjoint (krausStinespring K)
  have hσV : (krausStinespring K ∘L σ ∘L (krausStinespring K).adjoint).IsPositive :=
    hσPos.conj_adjoint (krausStinespring K)
  have hSuppV : (krausStinespring K ∘L ρ ∘L (krausStinespring K).adjoint).HasSupportLE
      (krausStinespring K ∘L σ ∘L (krausStinespring K).adjoint) :=
    hSupp.conj_isometry hV
  -- Step 3: partial-trace monotonicity on `F ⊗ ℂ^κ`.
  have hMono := quantumRelativeEntropy_partialTraceRight_le_of_hasSupportLE
    (EuclideanSpace.basisFun κ ℂ) hρV hσV hSuppV
  -- Step 1: the marginals are the channel outputs.
  have hEq := congrArg₂ (fun A B : F →L[ℂ] F => quantumRelativeEntropy A B)
    (toContinuousLinearMap_partialTraceRight_krausStinespring_conj K ρ)
    (toContinuousLinearMap_partialTraceRight_krausStinespring_conj K σ)
  -- Step 2: isometric invariance of `D`.
  have hInv := quantumRelativeEntropy_conj_isometry hV hρPos.isSelfAdjoint hσPos.isSelfAdjoint
  exact (hEq.symm.trans_le hMono).trans_eq hInv

/-- **Data-processing inequality for the quantum relative entropy** (full-rank inputs). For
strictly positive `ρ, σ` and a trace-preserving Kraus channel `Φ X = ∑ₖ Kₖ X Kₖ†`,
`D(Φ ρ ‖ Φ σ) ≤ D(ρ ‖ σ)`. No positivity of `Φ ρ, Φ σ` beyond what `Φ` provides is assumed. -/
theorem quantumRelativeEntropy_krausSum_le [Nonempty κ] (K : κ → E →L[ℂ] F)
    (hComplete : ∑ k, (K k).adjoint ∘L K k = 1) {ρ σ : E →L[ℂ] E}
    (hρPos : IsStrictlyPositive ρ) (hσPos : IsStrictlyPositive σ) :
    quantumRelativeEntropy (krausSumₗ K ρ) (krausSumₗ K σ) ≤ quantumRelativeEntropy ρ σ :=
  quantumRelativeEntropy_krausSum_le_of_hasSupportLE K hComplete
    (nonneg_iff_isPositive.mp hρPos.nonneg) (nonneg_iff_isPositive.mp hσPos.nonneg)
    (HasSupportLE.of_isStrictlyPositive hσPos)

end Coelestis.QuantumInformation
