import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropy
import ToMathlib.Analysis.InnerProductSpace.UnitaryTwirl
import Mathlib.Tactic

/-!
# QI-09 · Holevo bound for orthonormal-basis measurements

Finite faithful density operators need not commute. A uniform sign twirl in
the measurement basis erases off-diagonal entries. Apply AxQMLib's mixed-unitary
relative-entropy inequality, then evaluate both logarithms on that basis.
The output uses natural logarithms and the Born probabilities of the ensemble
mean. Arbitrary POVMs and singular signal states are outside this result.
-/

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace Module
open scoped InnerProductSpace
namespace Coelestis.QuantumInformation

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [CompleteSpace E] [IsScalarTower ℝ ℂ (E →L[ℂ] E)]
  [Fintype ι]

noncomputable def holevoBorn (b : OrthonormalBasis ι ℂ E) (A : E →L[ℂ] E) (i : ι) : ℝ :=
  (⟪b i, A (b i)⟫_ℂ).re

private lemma holevoDiagonal (b : OrthonormalBasis ι ℂ E) (A : E →L[ℂ] E)
    (hA : IsStrictlyPositive A) (i : ι) :
    b.diagonalOperator (fun j => ⟪b j, A (b j)⟫_ℂ) (b i) =
      (holevoBorn b A i : ℂ) • b i := by
  have hr : (holevoBorn b A i : ℂ) = ⟪b i, A (b i)⟫_ℂ := by
    apply Complex.conj_eq_iff_re.mp
    rw [inner_conj_symm, hA.isSelfAdjoint.isSymmetric.apply_clm]
  rw [b.diagonalOperator_apply_self, hr]

/-- Classical relative entropy of the basis distributions is bounded by
quantum relative entropy, without a shared eigenbasis assumption. -/
theorem holevo_basis_dpi (b : OrthonormalBasis ι ℂ E) (A B : E →L[ℂ] E)
    (hA : IsStrictlyPositive A) (hB : IsStrictlyPositive B) :
    (∑ i, holevoBorn b A i * (Real.log (holevoBorn b A i) - Real.log (holevoBorn b B i))) ≤
      quantumRelativeEntropy A B := by
  classical
  let u : (ι → Bool) → (E ≃ₗᵢ[ℂ] E) := fun ε =>
    Unitary.linearIsometryEquiv ⟨b.signDiagonal ε, b.signDiagonal_mem_unitary ε⟩
  let w : (ι → Bool) → ℝ := fun _ => ((2 : ℝ) ^ Fintype.card ι)⁻¹
  have hw : ∀ ε ∈ Finset.univ, 0 ≤ w ε := by intros; unfold w; positivity
  have hs : ∑ ε, w ε = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  let D := fun T : E →L[ℂ] E => b.diagonalOperator (fun i => ⟪b i, T (b i)⟫_ℂ)
  have he (T : E →L[ℂ] E) : (∑ ε, w ε • (u ε).conjStarAlgEquiv T) = D T := by
    have hc (ε : ι → Bool) : (u ε).conjStarAlgEquiv T =
        b.signDiagonal ε ∘L T ∘L adjoint (b.signDiagonal ε) := by
      apply ContinuousLinearMap.ext
      intro x
      rfl
    simp only [hc, w, ← Finset.smul_sum]
    rw [← Complex.coe_smul]
    simp only [Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    exact b.dephasing_average T
  have hd (T : E →L[ℂ] E) (ht : IsStrictlyPositive T) : IsSelfAdjoint (D T) := by
    rw [← he T]
    have hpos : IsStrictlyPositive (∑ ε, w ε • (u ε).conjStarAlgEquiv T) :=
      (convex_isStrictlyPositive (A := E →L[ℂ] E)).sum_mem hw hs
        (fun ε _ => (u ε).conjStarAlgEquiv_isStrictlyPositive_iff.mpr ht)
    exact hpos.isSelfAdjoint
  have h := quantumRelativeEntropy_sum_conjStarAlgEquiv_le Finset.univ u hA hB hw hs
  rw [he A, he B, quantumRelativeEntropy_def,
    (hd A hA).re_trace_cfc_comp_eq_sum_of_apply_eq_smul b (holevoDiagonal b A hA)
      (IsSelfAdjoint.continuousOn_log_spectrum (hd A hA)),
    (hd B hB).re_trace_cfc_comp_eq_sum_of_apply_eq_smul b (holevoDiagonal b B hB)
      (IsSelfAdjoint.continuousOn_log_spectrum (hd B hB)), ← Finset.sum_sub_distrib] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) h
  intro i _
  change _ = Real.log (holevoBorn b A i) * (⟪b i, D A (b i)⟫_ℂ).re -
    Real.log (holevoBorn b B i) * (⟪b i, D A (b i)⟫_ℂ).re
  have hi : D A (b i) = (holevoBorn b A i : ℂ) • b i := holevoDiagonal b A hA i
  rw [hi, inner_smul_right, b.inner_eq_one, mul_one, Complex.ofReal_re]
  ring

/-- The label-to-outcome mutual information is at most the Holevo quantity
in its average relative-entropy form for a faithful ensemble. -/
theorem holevo_basis_measurement {α : Type*} [Fintype α] (b : OrthonormalBasis ι ℂ E)
    (p : α → ℝ) (ρ : α → E →L[ℂ] E) (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hρ : ∀ a, IsStrictlyPositive (ρ a))
    (htr : ∀ a, LinearMap.trace ℂ E (ρ a).toLinearMap = 1) :
    let mean := ∑ a, p a • ρ a
    (∀ a, ∑ i, holevoBorn b (ρ a) i = 1) ∧
    (∑ a, p a * ∑ i, holevoBorn b (ρ a) i *
      (Real.log (holevoBorn b (ρ a) i) - Real.log (holevoBorn b mean i))) ≤
      ∑ a, p a * quantumRelativeEntropy (ρ a) mean := by
  dsimp only
  constructor
  · intro a
    have he := htr a
    rw [LinearMap.trace_eq_sum_inner _ b] at he
    simpa [holevoBorn, Complex.re_sum] using congrArg Complex.re he
  · have hm : IsStrictlyPositive (∑ a, p a • ρ a) :=
      (convex_isStrictlyPositive (A := E →L[ℂ] E)).sum_mem (fun a _ => hp a) hs
        (fun a _ => hρ a)
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (holevo_basis_dpi b _ _ (hρ a) hm) (hp a)

end Coelestis.QuantumInformation
