import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Ring.Finset
import QuantumInfo.Entropy.Relative
import ToMathlib.Analysis.InnerProductSpace.QuantumRelativeEntropyConvexNonfaithful

/-!
# QI-111 · Joint convexity on a common support in the diagonal sector

Represent commuting diagonal states by nonnegative coordinate lists. Use the
closed perspective y (x/y) log(x/y), with the common zero-support value zero.
On shared support the two denominators are positive. Dividing by the
mixed denominator reduces joint convexity to the scalar convexity of x log x,
and summation gives the diagonal entropy inequality for rank-deficient states.
-/

namespace Coelestis.QuantumInformation

/-- Real-valued relative-entropy coordinate on (x ≥ 0, y > 0) or (x = y = 0).
Outside this domain the real-valued expression does not represent relative entropy. -/
noncomputable def diagonalRelativeTerm (x y : ℝ) : ℝ :=
  y * ((x / y) * Real.log (x / y))

/-- Convexity of one coordinate of the diagonal relative entropy. -/
theorem diagonal_relative_term_joint_convex {x y x' y' t : ℝ}
    (hx : 0 ≤ x) (hx' : 0 ≤ x') (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hSupport : (0 < y ∧ 0 < y') ∨ (y = 0 ∧ y' = 0 ∧ x = 0 ∧ x' = 0)) :
    diagonalRelativeTerm ((1 - t) * x + t * x') ((1 - t) * y + t * y') ≤
      (1 - t) * diagonalRelativeTerm x y + t * diagonalRelativeTerm x' y' := by
  rcases hSupport with ⟨hy,hy'⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · let V := (1 - t) * y + t * y'
    have hV : 0 < V := by
      by_cases hz : t = 0
      · simpa [V, hz] using hy
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht') hy.le)
          (mul_pos (lt_of_le_of_ne ht (Ne.symm hz)) hy')
    let a := (1 - t) * y / V
    let b := t * y' / V
    have ha : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr ht') hy.le) hV.le
    have hb : 0 ≤ b := div_nonneg (mul_nonneg ht hy'.le) hV.le
    have hab : a + b = 1 := by
      dsimp [a, b]
      rw [← add_div]
      exact div_self hV.ne'
    have hmix : ((1 - t) * x + t * x') / V =
        a * (x / y) + b * (x' / y') := by
      dsimp [a, b]
      field_simp [hV.ne', hy.ne', hy'.ne']
      <;> ring
    have hJ := Real.convexOn_mul_log.2 (show x / y ∈ Set.Ici 0 by exact div_nonneg hx hy.le)
      (show x' / y' ∈ Set.Ici 0 by exact div_nonneg hx' hy'.le) ha hb hab
    have hScaled := mul_le_mul_of_nonneg_left hJ hV.le
    simp only [smul_eq_mul] at hScaled
    rw [← hmix] at hScaled
    have hRight : V * (a * (x / y * Real.log (x / y)) +
        b * (x' / y' * Real.log (x' / y'))) =
        (1 - t) * diagonalRelativeTerm x y + t * diagonalRelativeTerm x' y' := by
      dsimp [diagonalRelativeTerm, a, b]
      field_simp [hV.ne', hy.ne', hy'.ne']
      <;> ring
    rw [hRight] at hScaled
    exact hScaled
  · simp [diagonalRelativeTerm]

/-- Summing the scalar perspectives gives diagonal joint convexity on a common support. -/
theorem diagonal_relative_entropy_joint_convex {ι : Type*} [Fintype ι]
    (x y x' y' : ι → ℝ) {t : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hx' : ∀ i, 0 ≤ x' i) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hSupport : ∀ i, (0 < y i ∧ 0 < y' i) ∨
      (y i = 0 ∧ y' i = 0 ∧ x i = 0 ∧ x' i = 0)) :
    (∑ i, diagonalRelativeTerm ((1 - t) * x i + t * x' i) ((1 - t) * y i + t * y' i)) ≤
      (1 - t) * (∑ i, diagonalRelativeTerm (x i) (y i)) +
        t * (∑ i, diagonalRelativeTerm (x' i) (y' i)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    diagonal_relative_term_joint_convex (hx i) (hx' i) ht ht' (hSupport i)

-- ==== appended: R-QI01-18-19-56 (Claude Opus 5.5 medium, 2026-12-25) ====

/-!
## Restoring QI-19: joint convexity of `D(ρ‖σ) ∈ [0, ∞]` on all density matrices

Theory: for finitely many pairs of density matrices `(ρᵢ, σᵢ)` and weights `pᵢ ≥ 0` with
`Σ pᵢ = 1`, `D(Σ pᵢ ρᵢ ‖ Σ pᵢ σᵢ) ≤ Σ pᵢ D(ρᵢ‖σᵢ)` in `[0, ∞]`.

Setting: states are Physlib `MState d` on a finite type `d`; `D` is Physlib's `qRelativeEnt`
(`𝐃(ρ‖σ)`, valued in `ℝ≥0∞`), equal to `Tr ρ (log ρ - log σ)` when `ker σ ≤ ker ρ` and to `⊤`
otherwise. Weights enter as `ENNReal.ofReal pᵢ`, so a zero weight annihilates an infinite term.
No rank assumption is made on any state.

Proof sketch: if some `pᵢ > 0` has `ker σᵢ ⊄ ker ρᵢ`, the right side is `⊤`. Otherwise every
weighted pair satisfies the support condition, so does the mixture pair (`HermitianMat.ker_sum`),
and all values are finite. Transport the matrices to operators with `Matrix.toEuclideanCLM`, a
continuous star-algebra equivalence, so it commutes with `cfc Real.log` and preserves traces; then
Physlib's `⟪X, log X - log Y⟫` equals AxQMLib's `quantumRelativeEntropy`. AxQMLib's
`quantumRelativeEntropy_jointly_convex_sum_of_hasSupportLE` (joint convexity on the support
condition, obtained upstream from Lindblad's full-rank theorem by the `ε • 1` shift and a limit)
gives the real inequality over the positive weights, and `ENNReal.ofReal` carries it to `[0, ∞]`
using Physlib's nonnegativity `inner_log_sub_log_nonneg`.

Catalogue parent: QI-19.
-/

open Matrix
open scoped ComplexOrder InnerProductSpace RealInnerProductSpace

section RankDeficientJointConvexity
variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma trace_toEuclideanCLM (M : Matrix d d ℂ) :
    LinearMap.trace ℂ _ (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) M).toLinearMap = M.trace := by
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.trace_toLin_eq]

private lemma cfc_log_toEuclideanCLM (X : HermitianMat d ℂ) :
    cfc Real.log (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) X.mat) =
      Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) X.log.mat := by
  rw [HermitianMat.log, HermitianMat.mat_cfc]
  exact (StarAlgHom.map_cfc (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).toStarAlgHom Real.log X.mat
    (hφ := LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap)
    (hφa := X.H.isSelfAdjoint.map _)).symm

private lemma re_trace_log_comp (X Y : HermitianMat d ℂ) :
    RCLike.re (LinearMap.trace ℂ _
      ((cfc Real.log (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) Y.mat)).toLinearMap ∘ₗ
        (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) X.mat).toLinearMap)) = ⟪X, Y.log⟫ := by
  rw [cfc_log_toEuclideanCLM, ← ContinuousLinearMap.toLinearMap_comp,
    ← ContinuousLinearMap.mul_def, ← map_mul, trace_toEuclideanCLM,
    HermitianMat.inner_eq_re_trace, Matrix.trace_mul_comm]

/-- Bridge: Physlib's `⟪X, log X - log Y⟫` is AxQMLib's real-valued relative entropy of the
operators `toEuclideanCLM X` and `toEuclideanCLM Y`. -/
theorem inner_log_sub_log_eq_quantumRelativeEntropy (X Y : HermitianMat d ℂ) :
    ⟪X, X.log - Y.log⟫ = ContinuousLinearMap.quantumRelativeEntropy
      (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) X.mat)
      (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) Y.mat) := by
  rw [ContinuousLinearMap.quantumRelativeEntropy_def, re_trace_log_comp, re_trace_log_comp,
    inner_sub_right]


private lemma isPositive_toEuclideanCLM (ρ : MState d) :
    (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) ρ.M.mat).IsPositive := by
  rw [← ContinuousLinearMap.isPositive_toLinearMap_iff,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isPositive_toEuclideanLin_iff]
  exact HermitianMat.zero_le_iff.mp ρ.nonneg

private lemma hasSupportLE_toEuclideanCLM {ρ σ : MState d} (hKer : σ.M.ker ≤ ρ.M.ker) :
    (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) ρ.M.mat).HasSupportLE
      (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) σ.M.mat) := by
  rw [ContinuousLinearMap.hasSupportLE_iff, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact hKer

private lemma qRelativeEnt_eq_ofReal {ρ σ : MState d} (hKer : σ.M.ker ≤ ρ.M.ker) :
    𝐃(ρ‖σ) = ENNReal.ofReal ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
  apply EReal.coe_ennreal_injective
  rw [qRelativeEnt_ker hKer, EReal.coe_ennreal_ofReal,
    max_eq_left (inner_log_sub_log_nonneg hKer)]

private lemma toEuclideanCLM_mixture {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (X : ι → HermitianMat d ℂ) :
    Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (∑ i, p i • X i).mat =
      ∑ i ∈ Finset.univ.filter (fun i => 0 < p i),
        p i • Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (X i).mat := by
  have hSub : ∑ i ∈ Finset.univ.filter (fun i => 0 < p i),
        p i • Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (X i).mat =
      ∑ i, p i • Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (X i).mat := by
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun i _ hNot => ?_)
    have hZero : p i = 0 :=
      le_antisymm (not_lt.mp (fun hPos => hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hPos⟩)))
        (hp i)
    rw [hZero]
    exact zero_smul ℝ (Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (X i).mat)
  rw [hSub]
  rw [HermitianMat.mat_finset_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [HermitianMat.mat_smul, ← Complex.coe_smul, map_smul]
  rfl

private lemma ker_mixture_le {ι : Type*} [Fintype ι] (ρ σ : ι → MState d) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hAll : ∀ i, 0 < p i → (σ i).M.ker ≤ (ρ i).M.ker) :
    (∑ i, p i • (σ i).M).ker ≤ (∑ i, p i • (ρ i).M).ker := by
  rw [HermitianMat.ker_sum _ (fun i => smul_nonneg (hp i) (σ i).nonneg),
    HermitianMat.ker_sum _ (fun i => smul_nonneg (hp i) (ρ i).nonneg)]
  refine le_iInf (fun i => ?_)
  rcases (hp i).eq_or_lt with hZero | hPos
  · rw [← hZero, zero_smul, HermitianMat.ker_zero]; exact le_top
  · refine (iInf_le _ i).trans ?_
    rw [HermitianMat.ker_pos_smul _ hPos.ne', HermitianMat.ker_pos_smul _ hPos.ne']
    exact hAll i hPos

/-- Joint convexity of the quantum relative entropy `D(ρ‖σ) ∈ [0, ∞]` on all density matrices
(Lindblad 1974), with Physlib's `𝐃`, which is `+∞` exactly when `ker σ ⊄ ker ρ`. -/
theorem qRelativeEnt_jointly_convex {ι : Type*} [Fintype ι] (ρ σ : ι → MState d) (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hSum : ∑ i, p i = 1) (ρMix σMix : MState d)
    (hρMix : ρMix.M = ∑ i, p i • (ρ i).M) (hσMix : σMix.M = ∑ i, p i • (σ i).M) :
    𝐃(ρMix‖σMix) ≤ ∑ i, ENNReal.ofReal (p i) * 𝐃(ρ i‖σ i) := by
  by_cases hAll : ∀ i, 0 < p i → (σ i).M.ker ≤ (ρ i).M.ker
  swap
  · push Not at hAll
    obtain ⟨i, hPos, hKer⟩ := hAll
    have hTop : ENNReal.ofReal (p i) * 𝐃(ρ i‖σ i) = ⊤ := by
      rw [qRelativeEnt_eq_top_iff.mpr hKer, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hPos).ne']
    calc 𝐃(ρMix‖σMix) ≤ ⊤ := le_top
      _ = ENNReal.ofReal (p i) * 𝐃(ρ i‖σ i) := hTop.symm
      _ ≤ _ := Finset.single_le_sum (f := fun j => ENNReal.ofReal (p j) * 𝐃(ρ j‖σ j))
          (fun _ _ => bot_le) (Finset.mem_univ i)
  set t := Finset.univ.filter (fun i => 0 < p i) with ht
  have hMixKer : σMix.M.ker ≤ ρMix.M.ker := by
    rw [hρMix, hσMix]; exact ker_mixture_le ρ σ p hp hAll
  have hMem : ∀ i ∈ t, 0 < p i := fun i hi => (Finset.mem_filter.mp hi).2
  have hSumT : ∑ i ∈ t, p i = 1 := by
    rw [Finset.sum_filter_of_ne (fun i _ hNe => lt_of_le_of_ne (hp i) (Ne.symm hNe)), hSum]
  have hReal := ContinuousLinearMap.quantumRelativeEntropy_jointly_convex_sum_of_hasSupportLE t
    (ρ := fun i => Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (ρ i).M.mat)
    (σ := fun i => Matrix.toEuclideanCLM (n := d) (𝕜 := ℂ) (σ i).M.mat)
    (fun i _ => isPositive_toEuclideanCLM (ρ i)) (fun i _ => isPositive_toEuclideanCLM (σ i))
    (fun i hi => hasSupportLE_toEuclideanCLM (hAll i (hMem i hi))) (fun i _ => hp i) hSumT
  rw [← toEuclideanCLM_mixture p hp, ← toEuclideanCLM_mixture p hp, ← hρMix, ← hσMix,
    ← inner_log_sub_log_eq_quantumRelativeEntropy] at hReal
  simp only [← inner_log_sub_log_eq_quantumRelativeEntropy] at hReal
  rw [qRelativeEnt_eq_ofReal hMixKer]
  calc ENNReal.ofReal ⟪ρMix.M, ρMix.M.log - σMix.M.log⟫
      ≤ ENNReal.ofReal (∑ i ∈ t, p i * ⟪(ρ i).M, (ρ i).M.log - (σ i).M.log⟫) :=
        ENNReal.ofReal_le_ofReal hReal
    _ = ∑ i ∈ t, ENNReal.ofReal (p i) * 𝐃(ρ i‖σ i) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (hp i)
          (inner_log_sub_log_nonneg (hAll i (hMem i hi))))]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [ENNReal.ofReal_mul (hp i), qRelativeEnt_eq_ofReal (hAll i (hMem i hi))]
    _ ≤ ∑ i, ENNReal.ofReal (p i) * 𝐃(ρ i‖σ i) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)


end RankDeficientJointConvexity

end Coelestis.QuantumInformation
