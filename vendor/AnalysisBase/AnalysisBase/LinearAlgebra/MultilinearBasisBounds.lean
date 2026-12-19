import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

noncomputable section

/-- The operator norm of a continuous linear map on a finite-dimensional real inner-product space
is bounded by the sum of its values on an orthonormal basis. -/
theorem ContinuousLinearMap.opNorm_le_sum_orthonormalBasis
    {ι V E : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : OrthonormalBasis ι ℝ V) (A : V →L[ℝ] E) :
    ‖A‖ ≤ ∑ i, ‖A (b i)‖ := by
  refine A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
  calc
    ‖A x‖ = ‖A (∑ i, (b.repr x i) • b i)‖ := by rw [b.sum_repr]
    _ = ‖∑ i, (b.repr x i) • A (b i)‖ := by simp only [map_sum, map_smul]
    _ ≤ ∑ i, ‖(b.repr x i) • A (b i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖b.repr x i‖ * ‖A (b i)‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul]
    _ ≤ ‖x‖ * ∑ i, ‖A (b i)‖ := by
      rw [Finset.mul_sum]
      gcongr with i
      rw [b.repr_apply_apply]
      simpa using norm_inner_le_norm (𝕜 := ℝ) (b i) x
    _ = (∑ i, ‖A (b i)‖) * ‖x‖ := mul_comm _ _

namespace ContinuousMultilinearMap

/-- Recursive sum of the norms of all coordinate evaluations of an `n`-linear map. -/
def basisNormSum {ι V E : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : OrthonormalBasis ι ℝ V) :
    (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) E → ℝ
  | 0, A => ‖A 0‖
  | n + 1, A => ∑ i, basisNormSum b n (A.curryLeft (b i))

/-- The full multilinear operator norm is controlled by its finitely many orthonormal-basis
evaluations. -/
theorem opNorm_le_basisNormSum
    {ι V E : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : OrthonormalBasis ι ℝ V) (n : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) E) :
    ‖A‖ ≤ basisNormSum b n A := by
  induction n with
  | zero => simp [basisNormSum]
  | succ n ih =>
      rw [← A.curryLeft_norm]
      refine (ContinuousLinearMap.opNorm_le_sum_orthonormalBasis b A.curryLeft).trans ?_
      simp only [basisNormSum]
      exact Finset.sum_le_sum fun i _ => ih (A.curryLeft (b i))

end ContinuousMultilinearMap

open scoped BigOperators
noncomputable section

namespace ContinuousMultilinearMap

def basisCoordCLM {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (b : Module.Basis ι ℝ V) (i : ι) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp b.equivFun.toLinearMap)

end ContinuousMultilinearMap

theorem ContinuousLinearMap.opNorm_le_sum_basis_coord {ι V E : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Module.Basis ι ℝ V) (A : V →L[ℝ] E) :
    ‖A‖ ≤ ∑ i, ‖ContinuousMultilinearMap.basisCoordCLM b i‖ * ‖A (b i)‖ := by
  refine A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun x => ?_
  calc
    ‖A x‖ = ‖A (∑ i, (b.repr x) i • b i)‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖(b.repr x) i‖ * ‖A (b i)‖ := by
      have hmap : A (∑ i, (b.repr x) i • b i) =
          ∑ i, A ((b.repr x) i • b i) :=
        map_sum A (fun i => (b.repr x) i • b i) Finset.univ
      rw [hmap]
      refine (norm_sum_le _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, norm_smul]
    _ ≤ ∑ i, (‖ContinuousMultilinearMap.basisCoordCLM b i‖ * ‖x‖) * ‖A (b i)‖ := by
      gcongr with i
      exact (ContinuousMultilinearMap.basisCoordCLM b i).le_opNorm x
    _ = (∑ i, ‖ContinuousMultilinearMap.basisCoordCLM b i‖ * ‖A (b i)‖) * ‖x‖ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

namespace ContinuousMultilinearMap

def finiteBasisNormSum {ι V E : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Module.Basis ι ℝ V) :
    (n : ℕ) → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) E → ℝ
  | 0, A => ‖A 0‖
  | n + 1, A => ∑ i, ‖basisCoordCLM b i‖ * finiteBasisNormSum b n (A.curryLeft (b i))

theorem opNorm_le_finiteBasisNormSum {ι V E : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Module.Basis ι ℝ V) (n : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => V) E) :
    ‖A‖ ≤ finiteBasisNormSum b n A := by
  induction n with
  | zero => simp [finiteBasisNormSum]
  | succ n ih =>
      rw [← A.curryLeft_norm]
      refine (ContinuousLinearMap.opNorm_le_sum_basis_coord b A.curryLeft).trans ?_
      simp only [finiteBasisNormSum]
      gcongr with i
      exact ih (A.curryLeft (b i))

end ContinuousMultilinearMap



open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace ContinuousMultilinearMap

private theorem memLp_finiteBasisNormSum {ι V E X : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X]
    {μ : Measure X} {p : ENNReal} (b : Module.Basis ι ℝ V) :
    ∀ (n : ℕ) (F : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) E),
      (∀ w : Fin n → V, MemLp (fun x => F x w) p μ) →
      MemLp (fun x => finiteBasisNormSum b n (F x)) p μ := by
  intro n
  induction n with
  | zero =>
      intro F hF
      have hz : (fun i : Fin 0 => (Fin.elim0 i : V)) = 0 := Subsingleton.elim _ _
      simpa only [finiteBasisNormSum, Real.norm_eq_abs] using
        (hz ▸ hF (fun i => Fin.elim0 i)).norm
  | succ n ih =>
      intro F hF
      simp only [finiteBasisNormSum]
      apply memLp_finsetSum Finset.univ
      intro i _
      have hcur : MemLp (fun x => finiteBasisNormSum b n ((F x).curryLeft (b i))) p μ := by
        apply ih
        intro w
        simpa only [ContinuousMultilinearMap.curryLeft_apply] using
          hF (Fin.cons (b i) w)
      exact hcur.const_mul ‖basisCoordCLM b i‖

/-- A measurable family of multilinear maps is in `Lᵖ` when all of its fixed evaluations are. -/
theorem memLp_of_forall_eval_memLp {ι V E X : Type*} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X]
    {μ : Measure X} {p : ENNReal} (b : Module.Basis ι ℝ V) (n : ℕ)
    (F : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) E)
    (hFm : AEStronglyMeasurable F μ)
    (hEval : ∀ w : Fin n → V, MemLp (fun x => F x w) p μ) :
    MemLp F p μ := by
  letI := Fintype.ofFinite ι
  have hsum := memLp_finiteBasisNormSum b n F hEval
  exact hsum.mono' hFm (Filter.Eventually.of_forall fun x =>
    opNorm_le_finiteBasisNormSum b n (F x))

end ContinuousMultilinearMap


open Filter
open scoped Topology

namespace ContinuousMultilinearMap

private theorem tendsto_eLpNorm_sum_zero {I ι X : Type*} [Fintype ι]
    [MeasurableSpace X] {μ : Measure X} {l : Filter I}
    (G : ι → I → X → ℝ)
    (hG : ∀ j i, MemLp (G j i) 2 μ)
    (ht : ∀ j, Tendsto (fun i => (eLpNorm (G j i) 2 μ).toReal) l (nhds 0)) :
    Tendsto (fun i => (eLpNorm (fun x => ∑ j, G j i x) 2 μ).toReal) l (nhds 0) := by
  have hsum : Tendsto (fun i => ∑ j, (eLpNorm (G j i) 2 μ).toReal) l (nhds 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => ht j)
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Eventually.of_forall fun i => ?_) hsum
  have htop : (∑ j, eLpNorm (G j i) 2 μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun j _ => (hG j i).eLpNorm_ne_top
  have hle := eLpNorm_sum_le (μ := μ) (s := Finset.univ) (f := fun j => G j i)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hr := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_sum (fun j _ => (hG j i).eLpNorm_ne_top)] at hr
  have hfun : (∑ j, G j i) = (fun x => ∑ j, G j i x) := by
    funext x
    exact Finset.sum_apply x Finset.univ (fun j => G j i)
  rw [hfun] at hr
  exact hr

private theorem tendsto_eLpNorm_finiteBasisNormSum_zero {I ι V X : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace X]
    {μ : Measure X} {l : Filter I} [l.NeBot]
    (b : Module.Basis ι ℝ V) (n : ℕ)
    (F : I → X → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ)
    (hEval : ∀ i w, MemLp (fun x => F i x w) 2 μ)
    (ht : ∀ w, Tendsto (fun i => (eLpNorm (fun x => F i x w) 2 μ).toReal) l (nhds 0)) :
    Tendsto (fun i =>
      (eLpNorm (fun x => finiteBasisNormSum b n (F i x)) 2 μ).toReal) l (nhds 0) := by
    induction n with
    | zero =>
        have heq (i : I) : eLpNorm (fun x => ‖F i x 0‖) 2 μ =
            eLpNorm (fun x => F i x 0) 2 μ :=
          eLpNorm_norm _ (hEval i 0).aestronglyMeasurable
        simpa only [finiteBasisNormSum, heq] using ht 0
    | succ m ih =>
        change Tendsto (fun i => (eLpNorm (fun x => ∑ j : ι,
          ‖basisCoordCLM b j‖ * finiteBasisNormSum b m ((F i x).curryLeft (b j)))
          2 μ).toReal) l (nhds 0)
        apply tendsto_eLpNorm_sum_zero
        · intro j i
          exact (memLp_finiteBasisNormSum b m (fun x => (F i x).curryLeft (b j)) (fun w => by
            simpa only [curryLeft_apply] using hEval i (Fin.cons (b j) w))).const_mul _
        · intro j
          have hc : Tendsto (fun i => (eLpNorm
              (fun x => finiteBasisNormSum b m ((F i x).curryLeft (b j))) 2 μ).toReal)
              l (nhds 0) := ih _
                (fun i w => by simpa only [curryLeft_apply] using hEval i (Fin.cons (b j) w))
                (fun w => by simpa only [curryLeft_apply] using ht (Fin.cons (b j) w))
          have hh := (tendsto_const_nhds (x := ‖basisCoordCLM b j‖) (f := l)).mul hc
          have heq : (fun i => (eLpNorm (fun x => ‖basisCoordCLM b j‖ *
              finiteBasisNormSum b m ((F i x).curryLeft (b j))) 2 μ).toReal) =
              (fun i => ‖basisCoordCLM b j‖ * (eLpNorm (fun x =>
                finiteBasisNormSum b m ((F i x).curryLeft (b j))) 2 μ).toReal) := by
            funext i
            change (eLpNorm (‖basisCoordCLM b j‖ • (fun x =>
              finiteBasisNormSum b m ((F i x).curryLeft (b j)))) 2 μ).toReal = _
            rw [eLpNorm_const_smul, ENNReal.toReal_mul]
            simp
          rw [heq]
          simpa only [mul_zero] using hh

private theorem aestronglyMeasurable_of_forall_eval {ι V E X : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace X]
    {μ : Measure X} (b : Module.Basis ι ℝ V) (n : ℕ)
    (F : X → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) E)
    (hEval : ∀ w, AEStronglyMeasurable (fun x => F x w) μ) : AEStronglyMeasurable F μ := by
  induction n with
  | zero =>
      let e := continuousMultilinearCurryFin0 ℝ V E
      have heq : (fun x => e.symm (F x 0)) = F := by
        funext x
        exact e.symm_apply_apply (F x)
      rw [← heq]
      exact e.symm.continuous.comp_aestronglyMeasurable (hEval 0)
  | succ n ih =>
      let M := ContinuousMultilinearMap ℝ (fun _ : Fin n => V) E
      let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => V) E
      let term (j : ι) (x : X) : V →L[ℝ] M :=
        ContinuousLinearMap.smulRightL ℝ ℝ ℝ V M (basisCoordCLM b j) ((F x).curryLeft (b j))
      have hterm (j : ι) : AEStronglyMeasurable (term j) μ := by
        have hc := ih (fun x => (F x).curryLeft (b j)) (fun w => by
          simpa only [curryLeft_apply] using hEval (Fin.cons (b j) w))
        exact Continuous.comp_aestronglyMeasurable
          (ContinuousLinearMap.smulRightL ℝ ℝ ℝ V M (basisCoordCLM b j)).continuous hc
      have hsum : AEStronglyMeasurable (fun x => ∑ j, term j x) μ :=
        Finset.univ.aestronglyMeasurable_fun_sum fun j _ => hterm j
      have heq : (fun x => e.symm (∑ j, term j x)) = F := by
        funext x
        apply e.injective
        rw [e.apply_symm_apply]
        apply ContinuousLinearMap.ext
        intro v
        change (∑ j, term j x) v = (F x).curryLeft v
        calc
          (∑ j, term j x) v = ∑ j, (b.repr v) j • (F x).curryLeft (b j) := by
            simp only [ContinuousLinearMap.sum_apply, term,
              ContinuousLinearMap.smulRightL_apply_apply] <;> rfl
          _ = (F x).curryLeft (∑ j, (b.repr v) j • b j) := by
            rw [_root_.map_sum ((F x).curryLeft) (fun j => (b.repr v) j • b j) Finset.univ]
            exact Finset.sum_congr rfl fun j _ =>
              (_root_.map_smul ((F x).curryLeft) ((b.repr v) j) (b j)).symm
          _ = (F x).curryLeft v := by rw [b.sum_repr]
      rw [← heq]
      exact e.symm.continuous.comp_aestronglyMeasurable hsum

/-- Convergence in L2 of every fixed evaluation implies convergence of the full multilinear
operator norm, for a finite-dimensional domain. -/
theorem tendsto_eLpNorm_zero_of_forall_eval {I ι V X : Type*} [Finite ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace X]
    {μ : Measure X} {l : Filter I} [l.NeBot]
    (b : Module.Basis ι ℝ V) (n : ℕ)
    (F : I → X → ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ)
    (hEval : ∀ i w, MemLp (fun x => F i x w) 2 μ)
    (ht : ∀ w, Tendsto (fun i => (eLpNorm (fun x => F i x w) 2 μ).toReal) l (nhds 0)) :
    Tendsto (fun i => (eLpNorm (F i) 2 μ).toReal) l (nhds 0) := by
  letI := Fintype.ofFinite ι
  have hsum := tendsto_eLpNorm_finiteBasisNormSum_zero b n F hEval ht
  refine squeeze_zero' (g := fun i =>
      (eLpNorm (fun x => finiteBasisNormSum b n (F i x)) 2 μ).toReal)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hsum
  exact Eventually.of_forall fun i => ENNReal.toReal_mono
    ((memLp_finiteBasisNormSum b n (F i) (hEval i)).eLpNorm_ne_top)
    (eLpNorm_mono_real
      (aestronglyMeasurable_of_forall_eval b n (F i) (fun w => (hEval i w).aestronglyMeasurable))
      (fun x => opNorm_le_finiteBasisNormSum b n (F i x)))

end ContinuousMultilinearMap
