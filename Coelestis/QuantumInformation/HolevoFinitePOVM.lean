import Coelestis.QuantumInformation.HolevoSingularMeasurement
import Coelestis.QuantumInformation.PovmNaimarkIsometry

/-!
# QI-09 · Finite POVM Holevo bound in the Naimark representation

For every finite family of positive effects summing to one use the
square-root dilation of QI-120. The recorded probabilities are block
sums in its coordinate basis. Compression of those blocks is exactly
the original effect by povm_dilation_compression. The mean contains
each positively weighted signal in its support. Zero priors and singular
signals are allowed. Information is expressed in nats.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

noncomputable def holevoLift (M : κ → Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ (κ × ι) :=
  (povmDilation M).toEuclideanLin.toContinuousLinearMap

/-- The matrix isometry remains an isometry in the entropy API. -/
theorem holevo_lift_isometry (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef)
    (ht : ∑ k, M k = 1) : (holevoLift M).adjoint ∘L holevoLift M = 1 := by
  have h := congrArg (Matrix.toLpLin 2 2) (povm_dilation_isometry M hm ht)
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one] at h
  unfold holevoLift
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun h x

noncomputable def holevoOutcome (M : κ → Matrix ι ι ℂ)
    (A : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : κ → ℝ :=
  holevoBlock (EuclideanSpace.basisFun (κ × ι) ℂ)
    (holevoLift M ∘L A ∘L (holevoLift M).adjoint)

/-- Relative entropy decreases for every finite POVM, even with a singular mean. -/
theorem holevo_povm_dpi [Nonempty ι] (M : κ → Matrix ι ι ℂ)
    (hm : ∀ k, (M k).PosSemidef) (ht : ∑ k, M k = 1)
    (A B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (ha : A.IsPositive) (hb : B.IsPositive) (hs : A.HasSupportLE B) :
    (∑ k, holevoOutcome M A k * (Real.log (holevoOutcome M A k) -
      Real.log (holevoOutcome M B k))) ≤ quantumRelativeEntropy A B := by
  let V := holevoLift M
  have hv := holevo_lift_isometry M hm ht
  letI : IsScalarTower ℝ ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    ⟨fun r c T => ContinuousLinearMap.ext fun x => smul_assoc r c (T x)⟩
  letI : IsScalarTower ℝ ℂ (EuclideanSpace ℂ (κ × ι) →L[ℂ] EuclideanSpace ℂ (κ × ι)) :=
    ⟨fun r c T => ContinuousLinearMap.ext fun x => smul_assoc r c (T x)⟩
  exact (holevo_singular_blocks (EuclideanSpace.basisFun (κ × ι) ℂ) _ _
    (ha.conj_adjoint V) (hb.conj_adjoint V) (HasSupportLE.conj_isometry hv hs)).trans_eq
    (quantumRelativeEntropy_conj_isometry hv ha.isSelfAdjoint hb.isSelfAdjoint)

/-- Weighted information bound. Normalized priors and unit-trace states
are included explicitly in the ensemble formulation. -/
theorem holevo_finite_povm [Nonempty ι] [Fintype α] (M : κ → Matrix ι ι ℂ)
    (hm : ∀ k, (M k).PosSemidef) (ht : ∑ k, M k = 1)
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (_hp1 : ∑ a, p a = 1)
    (ρ : α → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hr : ∀ a, (ρ a).IsPositive)
    (_htr : ∀ a, LinearMap.trace ℂ _ (ρ a).toLinearMap = 1) :
    let σ := ∑ a, p a • ρ a
    (∑ a, p a * ∑ k, holevoOutcome M (ρ a) k *
      (Real.log (holevoOutcome M (ρ a) k) - Real.log (holevoOutcome M σ k))) ≤
      ∑ a, p a * quantumRelativeEntropy (ρ a) σ := by
  classical
  intro σ
  have hσ : σ.IsPositive := by
    apply isPositive_sum
    intro a _
    change ((p a : ℂ) • ρ a).IsPositive
    exact (hr a).smul_of_nonneg (by exact_mod_cast hp a)
  apply Finset.sum_le_sum
  intro a _
  by_cases hz : p a = 0
  · simp [hz]
  have hs : (ρ a).HasSupportLE σ := by
    let R := fun b => if a = b then ρ a else 0
    have hR (b) (_ : b ∈ Finset.univ) : (R b).HasSupportLE (ρ b) := by
      by_cases h : a = b
      · subst b
        simp only [R, if_true]
        exact le_rfl
      · simp only [R, if_neg h]
        intro x _
        exact LinearMap.mem_ker.mpr (by simp)
    have H := hasSupportLE_sum_smul Finset.univ (σ := ρ) (w := p)
      (fun b _ => hr b) hR (fun b _ => hp b)
    have ha : (p a • ρ a).HasSupportLE σ := by
      simpa [R, σ, smul_ite] using H
    intro x hx
    have hx' : σ x = 0 := LinearMap.mem_ker.mp hx
    have hy : p a • (ρ a x) = 0 := ha.apply_eq_zero hx'
    exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp hy).resolve_left hz)
  exact mul_le_mul_of_nonneg_left (holevo_povm_dpi M hm ht _ _ (hr a) hσ hs) (hp a)

end Coelestis.QuantumInformation
