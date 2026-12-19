import Coelestis.QuantumInformation.HolevoBornTrace

/-!
# QI-09 · Holevo's inequality for arbitrary finite measurements

Express the ensemble average of relative entropy as the entropy difference
by linearity in the cross term. Use the singular-outcome theorem with the
actual outcome marginal. The logarithm at a zero cell is harmless because
its weight is zero. The bound holds separately for every finite POVM.
Logarithms are natural.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module Filter
open scoped Topology ComplexOrder InnerProductSpace
namespace Coelestis.QuantumInformation

variable {α : Type*} [Fintype α]

/-- The Holevo quantity in relative-entropy and entropy-difference form. -/
theorem holevo_average_entropy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [CompleteSpace E]
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (ρ : α → E →L[ℂ] E) (hr : ∀ a, (ρ a).IsDensityOp) :
    let σ := ∑ a, p a • ρ a
    ∑ a, p a * quantumRelativeEntropy (ρ a) σ =
      σ.vonNeumannEntropy - ∑ a, p a * (ρ a).vonNeumannEntropy := by
  intro σ
  have hc : σ.toLinearMap = ∑ a, (p a : ℂ) • (ρ a).toLinearMap := by
    unfold σ
    rw [ContinuousLinearMap.toLinearMap_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Complex.coe_smul, ContinuousLinearMap.toLinearMap_smul]
  have hs : σ.IsDensityOp := by
    constructor
    · unfold σ
      refine isPositive_sum _ fun a _ => ?_
      rw [← Complex.coe_smul]
      exact (hr a).isPositive.smul_of_nonneg (by exact_mod_cast hp a)
    · rw [hc, map_sum]
      simp_rw [map_smul, smul_eq_mul, show ∀ a, LinearMap.trace ℂ E (ρ a).toLinearMap = 1
        from fun a => (hr a).2, mul_one]
      rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one]
  let T := (cfc Real.log σ).toLinearMap
  have H : T ∘ₗ σ.toLinearMap = ∑ a, (p a : ℂ) • (T ∘ₗ (ρ a).toLinearMap) := by
    rw [hc]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  have cross : ∑ a, p a * (LinearMap.trace ℂ E (T ∘ₗ (ρ a).toLinearMap)).re =
      -σ.vonNeumannEntropy := by
    have h : (LinearMap.trace ℂ E (T ∘ₗ σ.toLinearMap)).re = -σ.vonNeumannEntropy :=
      hs.re_trace_cfc_log_self_eq_neg_vonNeumannEntropy
    rw [H, map_sum, Complex.re_sum] at h
    simpa [map_smul, smul_eq_mul, Complex.mul_re] using h
  calc
    _ = ∑ a, (-(p a * (ρ a).vonNeumannEntropy) -
        p a * (LinearMap.trace ℂ E (T ∘ₗ (ρ a).toLinearMap)).re) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [(hr a).quantumRelativeEntropy_eq_neg_vonNeumannEntropy_sub, mul_sub, mul_neg]
      rfl
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, cross]; ring

/-- The outcome distribution is the Born law by holevo_outcome_trace.
Neither the states nor the effects need full support. -/
theorem holevo_information_le_entropy_difference {ι κ : Type*}
    [Fintype ι] [Nonempty ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : κ → Matrix ι ι ℂ) (hm : ∀ k, (M k).PosSemidef) (ht : ∑ k, M k = 1)
    (p : α → ℝ) (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1)
    (ρ : α → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hr : ∀ a, (ρ a).IsDensityOp) :
    (∑ a, p a * ∑ k, holevoOutcome M (ρ a) k *
      (Real.log (holevoOutcome M (ρ a) k) -
       Real.log (∑ j, p j * holevoOutcome M (ρ j) k))) ≤
      (∑ a, p a • ρ a).vonNeumannEntropy - ∑ a, p a * (ρ a).vonNeumannEntropy := by
  have h := holevo_finite_povm M hm ht p hp hp1 ρ (fun a => (hr a).1) (fun a => (hr a).2)
  dsimp only at h
  simp_rw [holevo_outcome_mean M hm p ρ] at h
  exact h.trans_eq (holevo_average_entropy p hp hp1 ρ hr)

end Coelestis.QuantumInformation
