import CoelestisStatements.CriticalPhenomena.IsingTransferSymmetric
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.Hermitian

/-!
# CP-05 · Positive leading eigenpair of the row transfer matrix

A symmetric strictly positive matrix maximizes its quadratic form on
the Euclidean unit sphere. Componentwise absolute values leave the
constraint unchanged and cannot decrease the quadratic form. The
maximizer is an eigenvector, and the strictly positive entries of the
matrix make every component of its image strictly positive. The
positive diagonal similarity carries this eigenpair to the row transfer.
-/

set_option autoImplicit false
open Matrix WithLp Set Metric
open scoped Matrix BigOperators

namespace Coelestis.CriticalPhenomena

theorem positive_symmetric_matrix_eigenpair {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (hp : ∀ i j, 0 < A i j) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v := by
  let T := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).toSelfAdjoint
  let S := sphere (0 : EuclideanSpace ℝ ι) 1
  obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℝ ι, y ≠ 0 := exists_ne 0
  have hS : S.Nonempty := by
    refine ⟨‖y‖⁻¹ • y, ?_⟩
    have hn : ‖y‖ ≠ 0 := (norm_pos_iff.mpr hy).ne'
    simp [S, norm_smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), hn]
  obtain ⟨x, hx, hxmax⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMaxOn hS
      T.val.reApplyInnerSelf_continuous.continuousOn
  let v : EuclideanSpace ℝ ι := toLp 2 (fun i => |x i|)
  have hvnorm : ‖v‖ = 1 := by
    have hn : ‖x‖ = 1 := by simpa [S] using hx
    have hsq : ‖v‖ ^ 2 = ‖x‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, v, sq_abs]
    nlinarith [norm_nonneg v]
  have hv : v ∈ S := by simpa [S] using hvnorm
  have hvn : v ≠ 0 := by
    intro h
    simp [h] at hvnorm
  have hquad (z : EuclideanSpace ℝ ι) :
      T.val.reApplyInnerSelf z = ∑ i, ∑ j, z i * A i j * z j := by
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, EuclideanSpace.inner_eq_star_dotProduct]
    change (ofLp z ⬝ᵥ (A *ᵥ ofLp z)) = _
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] <;> rfl
  have habs : T.val.reApplyInnerSelf x ≤ T.val.reApplyInnerSelf v := by
    rw [hquad, hquad]
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    change x i * A i j * x j ≤ |x i| * A i j * |x j|
    calc
      _ ≤ |x i * A i j * x j| := le_abs_self _
      _ = _ := by simp only [abs_mul, abs_of_pos (hp i j)]
  have hvmax : IsMaxOn T.val.reApplyInnerSelf (sphere 0 ‖v‖) v := by
    intro z hz
    rw [hvnorm] at hz
    exact (hxmax hz).trans habs
  obtain ⟨r, hr⟩ : ∃ r : ℝ, A.toEuclideanLin v = r • v := by
    have hvec := (T.prop.hasEigenvector_of_isMaxOn hvn hvmax).1
    exact ⟨_, Module.End.mem_eigenspace_iff.mp hvec⟩
  have he (i : ι) : (A *ᵥ ofLp v) i = r * v i := congrArg (fun z : EuclideanSpace ℝ ι => z i) hr
  have hnonneg (i : ι) : 0 ≤ v i := abs_nonneg _
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact hvn (by ext i; exact hh i)
  have hposImage (i : ι) : 0 < (A *ᵥ ofLp v) i := by
    change 0 < ∑ j, A i j * v j
    exact (mul_pos (hp i i₀) (lt_of_le_of_ne (hnonneg i₀) hi₀.symm)).trans_le
      (Finset.single_le_sum (fun j _ => mul_nonneg (hp i j).le (hnonneg j)) (Finset.mem_univ i₀))
  have hposR : 0 < r := by
    have h := hposImage i₀
    rw [he] at h
    exact pos_of_mul_pos_left h (hnonneg i₀)
  refine ⟨r, hposR, ofLp v, ?_, ?_⟩
  · intro i
    have h := hposImage i
    rw [he] at h
    exact pos_of_mul_pos_right h hposR.le
  · funext i
    exact he i

theorem ising_transfer_positive_eigenpair (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v := by
  have hSym : (isingTransferSymmetric w K).IsHermitian := by
    ext i j
    simpa using (ising_transfer_symmetric_gauge w K j i).2.1
  obtain ⟨r, hr, v, hv, he⟩ := positive_symmetric_matrix_eigenpair _ hSym
    (fun i j => (ising_transfer_symmetric_gauge w K i j).1)
  exact ⟨r, hr, _, ising_transfer_eigenvector_from_symmetric w K r v hv he⟩

theorem ising_transfer_positive_eigenvector_nezero (w : ℕ) (K : ℝ)
    (r : ℝ) (v : (Fin (w + 1) → Bool) → ℝ)
    (hv : ∀ i, 0 < v i) :
    v ≠ 0 := by
  intro h
  have hzero : v (fun _ => false) = 0 := by simpa [h]
  exact (hv (fun _ => false)).ne' hzero

end CoelestisStatements.CriticalPhenomena

namespace Coelestis.CriticalPhenomena

theorem ising_transfer_positive_eigenpair_exists (w : ℕ) (K : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : (Fin (w + 1) → Bool) → ℝ,
      (∀ i, 0 < v i) ∧ isingTorusTransfer w K *ᵥ v = r • v :=
  ising_transfer_positive_eigenpair w K

end CoelestisStatements.CriticalPhenomena
