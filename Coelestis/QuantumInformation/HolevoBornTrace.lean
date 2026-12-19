import Coelestis.QuantumInformation.HolevoFinitePOVM

/-!
# QI-09 · The dilated block probabilities are the original Born rule

Cyclicity of the rectangular trace moves the isometry to the output
space. Each coordinate projector then retains precisely one outcome.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Identification for any input, without invertibility of an effect. -/
theorem holevo_outcome_trace (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef)
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (k : κ) :
    holevoOutcome M A k =
      (LinearMap.trace ℂ _ (A.toLinearMap ∘ₗ (M k).toEuclideanLin)).re := by
  let V := (povmDilation M).toEuclideanLin
  let P := (povmCoordinateProjector (ι := ι) k).toEuclideanLin
  let b := EuclideanSpace.basisFun (κ × ι) ℂ
  have hc : (M k).toEuclideanLin = (V.adjoint ∘ₗ P) ∘ₗ V := by
    have H := congrArg (Matrix.toLpLin 2 2) (povm_dilation_compression M hm k)
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same] at H
    unfold V P
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact H.symm
  have proj (l : κ) (j : ι) : P (b (l,j)) = if l = k then b (l,j) else 0 := by
    unfold P b
    rw [EuclideanSpace.basisFun_apply]
    change WithLp.toLp 2 ((povmCoordinateProjector (ι := ι) k).mulVec
      (Pi.single (l,j) (1 : ℂ))) = _
    rw [povmCoordinateProjector, Matrix.diagonal_mulVec_single]
    by_cases h : l = k
    · simp only [if_pos h, mul_one] <;> rfl
    · simp only [if_neg h, zero_mul, Pi.single_zero, WithLp.toLp_zero]
  rw [hc, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm',
    LinearMap.trace_eq_sum_inner _ b, Fintype.sum_prod_type, Complex.re_sum]
  have each (l : κ) : (∑ j : ι, ⟪b (l,j),
      (V ∘ₗ A.toLinearMap ∘ₗ V.adjoint ∘ₗ P) (b (l,j))⟫_ℂ).re =
      if l = k then holevoOutcome M A k else 0 := by
    by_cases h : l = k
    · subst l
      rw [if_pos rfl, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [LinearMap.comp_apply, proj, if_true]
      rfl
    · simp [LinearMap.comp_apply, proj, h]
  change holevoOutcome M A k = ∑ l : κ, (∑ j : ι, ⟪b (l,j),
    (V ∘ₗ A.toLinearMap ∘ₗ V.adjoint ∘ₗ P) (b (l,j))⟫_ℂ).re
  simp_rw [each]
  simp

/-- Positive input of trace one gives a probability law, including when
some of the effects vanish. -/
theorem holevo_outcome_law (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef)
    (ht : ∑ k, M k = 1) (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (ha : A.IsPositive) (htr : LinearMap.trace ℂ _ A.toLinearMap = 1) :
    (∀ k, 0 ≤ holevoOutcome M A k) ∧ ∑ k, holevoOutcome M A k = 1 := by
  constructor
  · intro k
    unfold holevoOutcome holevoBlock
    exact Finset.sum_nonneg fun j _ => (ha.conj_adjoint (holevoLift M)).re_inner_nonneg_right _
  · have h := (trace_conj_isometry (holevo_lift_isometry M hm ht) A).trans htr
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (κ × ι) ℂ),
      Fintype.sum_prod_type] at h
    simpa only [holevoOutcome, holevoBlock, holevoBorn, Complex.re_sum,
      ContinuousLinearMap.coe_coe, Complex.one_re] using congrArg Complex.re h

/-- The distribution used as the reference by the information bound
is exactly the marginal obtained by averaging over the source label. -/
theorem holevo_outcome_mean {α : Type*} [Fintype α]
    (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef)
    (p : α → ℝ) (ρ : α → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (k : κ) :
    holevoOutcome M (∑ a, p a • ρ a) k = ∑ a, p a * holevoOutcome M (ρ a) k := by
  have he : (∑ a, p a • ρ a).toLinearMap ∘ₗ (M k).toEuclideanLin =
      ∑ a, (p a : ℂ) • ((ρ a).toLinearMap ∘ₗ (M k).toEuclideanLin) := by
    rw [ContinuousLinearMap.toLinearMap_sum]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, _root_.smul_apply, Complex.coe_smul]
  simp_rw [holevo_outcome_trace M hm]
  rw [he, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [map_smul, smul_eq_mul, Complex.mul_re]

end Coelestis.QuantumInformation
