import Coelestis.CriticalPhenomena.MerminWagnerPressureParent
import PhyslibAlpha.Mathematics.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Subadditive
import Mathlib.Order.Interval.Finset.Nat

/-!
# CP-11 · Thermodynamic pressure of finite-range quantum rings

Retargeting finitely many bonds changes the log Gibbs partition by a
controlled boundary cost. Two independent fragments factorize even
when the operators inside either fragment fail to commute. Together
these facts give an almost-subadditive pressure sequence.
-/

set_option autoImplicit false
open Filter Matrix Set
open scoped BigOperators ComplexConjugate Kronecker Topology

namespace Coelestis.CriticalPhenomena

/-- A disjoint pair of finite site sets, with shifts acting separately on
each part, embedded in a common site type. -/
def mwSplitRingShift {V W S D : Type*} (e : V ⊕ W ≃ S)
    (s : V → D → V) (t : W → D → W) (x : S) (j : D) : S :=
  e (Sum.map (fun v => s v j) (fun w => t w j) (e.symm x))

/-- The total log partition of a positive-length periodic ring, extended
by zero at length zero for the subadditivity argument. -/
noncomputable def mwPeriodicRingLogPartition {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) (n : ℕ) : ℝ :=
  if hn : n = 0 then 0 else
    letI : NeZero n := ⟨hn⟩
    Real.log (mwQuantumPartition
      (mw_finite_range_hermitian q (fun (x : ZMod n) j => x + (r j : ZMod n)) J (fun _ => 1) b) β)

private noncomputable def mwRingGibbsEval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun X := mwAverage (mwQuantumWeights hH β)
    ((Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary).symm X)
  map_add' X Y := by simp [mwAverage, Matrix.add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' z X := by
    simp only [RingHom.id_apply, mwAverage, map_smul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem mw_ring_gibbs_normalization {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (mwRingGibbsEval hH β) 1 = 1 := by
  let C := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary).symm
  have hZ : 0 < mwQuantumPartition hH β :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hp : (∑ i, mwQuantumWeights hH β i) = 1 := by
    unfold mwQuantumWeights
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  change mwAverage (mwQuantumWeights hH β) (C 1) = _
  simpa only [map_one, mwAverage, Matrix.one_apply_eq, mul_one, ← Complex.ofReal_sum, hp,
    Complex.ofReal_one]

private theorem mw_ring_gibbs_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (X : Matrix ι ι ℂ) :
    (mwRingGibbsEval hH β) (star X) = conj ((mwRingGibbsEval hH β) X) := by
  let C := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary).symm
  change mwAverage (mwQuantumWeights hH β) (C (star X)) =
    conj (mwAverage (mwQuantumWeights hH β) (C X))
  simp only [map_star, mwAverage, Matrix.star_apply, Complex.star_def, map_sum, map_mul,
    Complex.conj_ofReal]

private theorem mw_ring_gibbs_positive {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (X : Matrix ι ι ℂ) :
    0 ≤ ((mwRingGibbsEval hH β) (star X * X)).re := by
  let C := (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hH.eigenvectorUnitary).symm
  let p := mwQuantumWeights hH β
  have hZ : 0 < mwQuantumPartition hH β :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  change 0 ≤ (mwAverage p (C (star X * X))).re
  simp only [map_mul, map_star, mwAverage, Complex.re_sum, Complex.re_ofReal_mul]
  apply Finset.sum_nonneg
  intro i _
  refine mul_nonneg (div_nonneg (Real.exp_pos _).le hZ.le) ?_
  simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem mw_ring_gibbs_bond {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (q : ℕ) (i j : V) {H : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ}
    (hH : H.IsHermitian) (β : ℝ) :
    let X := fun i => mwHigherSpinSite i (mwHigherSpinX q)
    let Y := fun i => mwHigherSpinSite i (mwHigherSpinY q)
    let Z := fun i => mwHigherSpinSite i (mwHigherSpinZ q)
    |((mwRingGibbsEval hH β) (X i * X j + Y i * Y j + Z i * Z j)).re| ≤ mwHigherSpinCasimir q := by
  let X := fun i : V => mwHigherSpinSite i (mwHigherSpinX q)
  let Y := fun i : V => mwHigherSpinSite i (mwHigherSpinY q)
  let Z := fun i : V => mwHigherSpinSite i (mwHigherSpinZ q)
  let E := mwRingGibbsEval hH β
  have ⟨hX, hY, hZ, hC⟩ := mw_higher_spin_tensor_sites (V := V) q
  have hXs (i) : star (X i) = X i := hX.1 i
  have hYs (i) : star (Y i) = Y i := hY i
  have hZs (i) : star (Z i) = Z i := hZ i
  have hC' (i) : (E (X i * X i)).re + (E (Y i * Y i)).re + (E (Z i * Z i)).re =
      mwHigherSpinCasimir q := by
    have h : X i * X i + Y i * Y i + Z i * Z i = (mwHigherSpinCasimir q : ℂ) • 1 := hC i
    have hh := congrArg (fun M => (E M).re) h
    simpa only [map_add, map_smul, Complex.add_re, mw_ring_gibbs_normalization hH β,
      smul_eq_mul, mul_one, Complex.ofReal_re, E] using hh
  have hPair (A B : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ)
      (hA : star A = A) (hB : star B = B) :
      -( (E (A * A)).re + (E (B * B)).re) ≤ 2 * (E (A * B)).re ∧
        2 * (E (A * B)).re ≤ (E (A * A)).re + (E (B * B)).re := by
    have hBA : (E (B * A)).re = (E (A * B)).re := by
      have h := congrArg Complex.re (mw_ring_gibbs_star hH β (A * B))
      simpa only [star_mul, hA, hB, Complex.conj_re, E] using h
    have hPlus := mw_ring_gibbs_positive hH β (A + B)
    have hMinus := mw_ring_gibbs_positive hH β (A - B)
    change 0 ≤ (E (star (A + B) * (A + B))).re at hPlus
    change 0 ≤ (E (star (A - B) * (A - B))).re at hMinus
    simp only [star_add, star_sub, hA, hB, mul_add, add_mul, mul_sub, sub_mul,
      map_add, map_sub, Complex.add_re, Complex.sub_re, hBA] at hPlus hMinus
    exact ⟨by linarith only [hPlus], by linarith only [hMinus]⟩
  have hx := hPair (X i) (X j) (hXs i) (hXs j)
  have hy := hPair (Y i) (Y j) (hYs i) (hYs j)
  have hz := hPair (Z i) (Z j) (hZs i) (hZs j)
  change |(E (X i * X j + Y i * Y j + Z i * Z j)).re| ≤ mwHigherSpinCasimir q
  simp only [map_add, Complex.add_re]
  exact abs_le.mpr ⟨by linarith [hx.1, hy.1, hz.1, hC' i, hC' j],
    by linarith [hx.2, hy.2, hz.2, hC' i, hC' j]⟩

set_option maxHeartbeats 1200000 in
private theorem mw_ring_retargeted_eval_bound {V D : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype D]
    (q : ℕ) (s t : V → D → V) (J : D → ℝ) (σ : V → ℝ) (β b : ℝ)
    {H : Matrix (V → Fin (q + 1)) (V → Fin (q + 1)) ℂ} (hH : H.IsHermitian) :
      |((mwRingGibbsEval hH β) (mwFiniteRangeHamiltonian q s J σ b -
        mwFiniteRangeHamiltonian q t J σ b)).re| ≤
        (2 * mwHigherSpinCasimir q) *
          ∑ j, |J j| * ((Finset.univ.filter (fun i : V => s i j ≠ t i j)).card : ℝ) := by
    classical
    let K := ∑ j, |J j| * ((Finset.univ.filter (fun i : V => s i j ≠ t i j)).card : ℝ)
    let bound := (2 * mwHigherSpinCasimir q) * K
    let E := mwRingGibbsEval hH β
    let X := fun i : V => mwHigherSpinSite i (mwHigherSpinX q)
    let Y := fun i : V => mwHigherSpinSite i (mwHigherSpinY q)
    let Z := fun i : V => mwHigherSpinSite i (mwHigherSpinZ q)
    let O (i j) := X i * X j + Y i * Y j + Z i * Z j
    have hDiff : mwFiniteRangeHamiltonian q s J σ b - mwFiniteRangeHamiltonian q t J σ b =
        ∑ j, ∑ i : V, (J j : ℂ) • (O i (t i j) - O i (s i j)) := by
      unfold mwFiniteRangeHamiltonian mwWeightedSignedHamiltonian
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      change (J j : ℂ) • -(O i (s i j)) - (J j : ℂ) • -(O i (t i j)) = _
      rw [← smul_sub, neg_sub_neg]
    change |(E (mwFiniteRangeHamiltonian q s J σ b -
      mwFiniteRangeHamiltonian q t J σ b)).re| ≤ bound
    rw [hDiff]
    simp only [map_sum, map_smul, map_sub, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, Complex.sub_re]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j, ∑ i ∈ Finset.univ.filter (fun i : V => s i j ≠ t i j),
          |J j| * (2 * mwHigherSpinCasimir q) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Finset.sum_filter]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        by_cases h : s i j = t i j
        · simp [h]
        · rw [ite_eq_left h, abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          have ha := mw_ring_gibbs_bond q i (t i j) hH β
          have hb := mw_ring_gibbs_bond q i (s i j) hH β
          exact (abs_sub _ _).trans (by linarith only [ha, hb])
      _ = bound := by
        dsimp only [bound, K]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring

private theorem mw_ring_log_partition_change_of_eval {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (β K : ℝ)
    (hAA : |((mwRingGibbsEval hA β) (A - B)).re| ≤ K)
    (hBB : |((mwRingGibbsEval hB β) (A - B)).re| ≤ K) :
    |Real.log (mwQuantumPartition hA β) - Real.log (mwQuantumPartition hB β)| ≤ |β| * K := by
  have hAB : (-β) * ((mwRingGibbsEval hA β) (B - A)).re ≤
      Real.log (mwQuantumPartition hB β) - Real.log (mwQuantumPartition hA β) :=
    mw_quantum_log_partition_tangent hA hB β
  have hBA : (-β) * ((mwRingGibbsEval hB β) (A - B)).re ≤
      Real.log (mwQuantumPartition hA β) - Real.log (mwQuantumPartition hB β) :=
    mw_quantum_log_partition_tangent hB hA β
  rw [← neg_sub A B, map_neg, Complex.neg_re] at hAB
  have hMul (x : ℝ) (hx : |x| ≤ K) : |β * x| ≤ |β| * K := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [hBA, (abs_le.mp (hMul _ hBB)).2],
    by linarith only [hAB, (abs_le.mp (hMul _ hAA)).1]⟩

/-- Changing the target of selected finite-range bonds changes the
unnormalized log partition by at most the exchange-weighted number of
changed bonds times the uniform spin Casimir bound. -/
theorem mw_retargeted_log_partition_bound {V D : Type*}
    [Fintype V] [DecidableEq V] [Nonempty V] [Fintype D]
    (q : ℕ) (s t : V → D → V) (J : D → ℝ) (σ : V → ℝ) (β b : ℝ) :
    let hS := mw_finite_range_hermitian q s J σ b
    let hT := mw_finite_range_hermitian q t J σ b
    |Real.log (mwQuantumPartition hS β) - Real.log (mwQuantumPartition hT β)| ≤
      (2 * |β| * mwHigherSpinCasimir q) *
        ∑ j, |J j| * ((Finset.univ.filter (fun i : V => s i j ≠ t i j)).card : ℝ) := by
  let A := mwFiniteRangeHamiltonian q s J σ b
  let B := mwFiniteRangeHamiltonian q t J σ b
  let hA : A.IsHermitian := mw_finite_range_hermitian q s J σ b
  let hB : B.IsHermitian := mw_finite_range_hermitian q t J σ b
  let K := ∑ j, |J j| * ((Finset.univ.filter (fun i : V => s i j ≠ t i j)).card : ℝ)
  let M := (2 * mwHigherSpinCasimir q) * K
  change |Real.log (mwQuantumPartition hA β) - Real.log (mwQuantumPartition hB β)| ≤
    (2 * |β| * mwHigherSpinCasimir q) * K
  rw [show (2 * |β| * mwHigherSpinCasimir q) * K = |β| * M by dsimp only [M]; ring]
  exact mw_ring_log_partition_change_of_eval hA hB β M
    (mw_ring_retargeted_eval_bound q s t J σ β b hA)
    (mw_ring_retargeted_eval_bound q s t J σ β b hB)

/-- Exact Gibbs partition factorization for two independent Hermitian
fragments. -/
theorem mw_quantum_partition_kronecker_sum {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hS : (A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B).IsHermitian) (β : ℝ) :
    mwQuantumPartition hS β = mwQuantumPartition hA β * mwQuantumPartition hB β := by
  rw [← Complex.ofReal_inj, Complex.ofReal_mul, mw_quantum_partition_eq_trace_exp,
    mw_quantum_partition_eq_trace_exp, mw_quantum_partition_eq_trace_exp]
  change Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) •
    (A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ B))) = _
  rw [smul_add, ← smul_kronecker, ← kronecker_smul]
  let X := (((-β : ℝ) : ℂ) • A)
  let Y := (((-β : ℝ) : ℂ) • B)
  change Matrix.trace (NormedSpace.exp (X ⊗ₖ (1 : Matrix κ κ ℂ) +
    (1 : Matrix ι ι ℂ) ⊗ₖ Y)) = Matrix.trace (NormedSpace.exp X) * Matrix.trace (NormedSpace.exp Y)
  exact (congrArg Matrix.trace (Matrix.exp_kronecker_one_add_one_kronecker X Y)).trans
    (Matrix.trace_kronecker (NormedSpace.exp X) (NormedSpace.exp Y))

/-- Uniform bounded additivity defect gives an intensive real limit. -/
theorem mw_almost_additive_ring_pressure (g : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hZero : g 0 = 0)
    (h : ∀ m n, 0 < m → 0 < n → |g (m + n) - (g m + g n)| ≤ C) :
    ∃ p : ℝ, Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 p) := by
  let f (n : ℕ) := g n + C
  have hSub : Subadditive f := by
    intro m n
    by_cases hm : 0 < m <;> by_cases hn : 0 < n
    · have hh := (abs_le.mp (h m n hm hn)).2
      dsimp [f]
      linarith
    all_goals
      have hm0 : m = 0 ∨ n = 0 := by omega
      rcases hm0 with h0 | h0 <;> simp [f, h0, hZero, hC]
  have hLower (n : ℕ) : (n : ℝ) * (g 1 - C) ≤ g n := by
    induction n with
    | zero => simp [hZero]
    | succ n ih =>
      by_cases hn : 0 < n
      · have hh := (abs_le.mp (h n 1 hn zero_lt_one)).1
        rw [Nat.cast_succ]
        linarith only [ih, hh]
      · have h0 : n = 0 := by omega
        subst n
        simp [hC]
  have hBdd : BddBelow (Set.range fun n : ℕ => f n / n) := by
    refine ⟨min 0 (g 1 - C), ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : 0 < n
    · exact (min_le_right _ _).trans ((le_div_iff₀ (by exact_mod_cast hn)).2
        (by dsimp [f]; linarith [hLower n]))
    · have h0 : n = 0 := by omega
      simp [h0]
  have hF := hSub.tendsto_lim hBdd
  have hErr := tendsto_const_div_atTop_nhds_zero_nat C
  refine ⟨hSub.lim, ?_⟩
  have hEq (n : ℕ) : f n / (n : ℝ) - C / (n : ℝ) = g n / (n : ℝ) := by
    dsimp [f]
    rw [add_div, add_sub_cancel_right]
  simpa only [hEq, sub_zero] using hF.sub hErr

private def mw_ring_split_basis {V W S ι : Type*} (e : V ⊕ W ≃ S) :
    (S → ι) ≃ (V → ι) × (W → ι) :=
  (Equiv.arrowCongr e.symm (Equiv.refl ι)).trans (Equiv.sumArrowEquivProdArrow V W ι)

private def mw_ring_left_lift {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] : Matrix ι ι ℂ →ₐ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix κ κ ℂ)
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker _ _ _
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker, Matrix.one_kronecker_one]

private def mw_ring_right_lift {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] : Matrix κ κ ℂ →ₐ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun X := (1 : Matrix ι ι ℂ) ⊗ₖ X
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ _ _
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.kronecker_smul, Matrix.one_kronecker_one]

open scoped Matrix.Norms.Operator in
private theorem mw_ring_reindex_partition {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hR : (Matrix.reindex e e H).IsHermitian) (β : ℝ) :
    mwQuantumPartition hR β = mwQuantumPartition hH β := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have hCont : Continuous f := f.toLinearEquiv.continuous_of_finiteDimensional
  have hExp := (NormedSpace.map_exp f.toAlgHom hCont (((-β : ℝ) : ℂ) • H))
  rw [map_smul] at hExp
  rw [← Complex.ofReal_inj, mw_quantum_partition_eq_trace_exp, mw_quantum_partition_eq_trace_exp]
  change Matrix.trace (NormedSpace.exp (((-β : ℝ) : ℂ) • f H)) = _
  refine (congrArg Matrix.trace hExp.symm).trans ?_
  change (∑ j, NormedSpace.exp (((-β : ℝ) : ℂ) • H) (e.symm j) (e.symm j)) = _
  exact e.symm.sum_comp (fun i : ι => NormedSpace.exp (((-β : ℝ) : ℂ) • H) i i)

private theorem mw_ring_split_basis_left {V W S ι : Type*} (e : V ⊕ W ≃ S)
    (x : (V → ι) × (W → ι)) (i : V) :
    (mw_ring_split_basis e).symm x (e (Sum.inl i)) = x.1 i := by
  change Sum.elim x.1 x.2 (e.symm (e (Sum.inl i))) = _
  simp

private theorem mw_ring_split_basis_right {V W S ι : Type*} (e : V ⊕ W ≃ S)
    (x : (V → ι) × (W → ι)) (i : W) :
    (mw_ring_split_basis e).symm x (e (Sum.inr i)) = x.2 i := by
  change Sum.elim x.1 x.2 (e.symm (e (Sum.inr i))) = _
  simp

private theorem mw_ring_split_site_left {V W S : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
    (e : V ⊕ W ≃ S) (q : ℕ) (i : V) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    Matrix.reindexStarAlgEquiv ℂ ℂ (mw_ring_split_basis e) (mwHigherSpinSite (e (Sum.inl i)) A) =
      mw_ring_left_lift (mwHigherSpinSite i A) := by
  classical
  rw [show mw_ring_left_lift (ι := V → Fin (q + 1)) (κ := W → Fin (q + 1))
      (mwHigherSpinSite i A) =
        mwHigherSpinSite i A ⊗ₖ (CertifiedGaps.piTensor
          (fun _ : W => (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ))) by
    rw [CertifiedGaps.piTensor_one]; rfl]
  ext x y
  change (mwHigherSpinSite (e (Sum.inl i)) A) ((mw_ring_split_basis e).symm x)
    ((mw_ring_split_basis e).symm y) = _
  simp only [mwHigherSpinSite, CertifiedGaps.piTensor_apply]
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp [mw_ring_split_basis_left]
  rw [CertifiedGaps.piTensor_apply, CertifiedGaps.piTensor_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [mw_ring_split_basis_right e x j, mw_ring_split_basis_right e y j]

private theorem mw_ring_split_site_right {V W S : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Fintype S] [DecidableEq S]
    (e : V ⊕ W ≃ S) (q : ℕ) (i : W) (A : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ) :
    Matrix.reindexStarAlgEquiv ℂ ℂ (mw_ring_split_basis e) (mwHigherSpinSite (e (Sum.inr i)) A) =
      mw_ring_right_lift (mwHigherSpinSite i A) := by
  classical
  rw [show mw_ring_right_lift (ι := V → Fin (q + 1)) (κ := W → Fin (q + 1))
      (mwHigherSpinSite i A) =
        (CertifiedGaps.piTensor (fun _ : V => (1 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ))) ⊗ₖ
          mwHigherSpinSite i A by
    rw [CertifiedGaps.piTensor_one]; rfl]
  ext x y
  change (mwHigherSpinSite (e (Sum.inr i)) A) ((mw_ring_split_basis e).symm x)
    ((mw_ring_split_basis e).symm y) = _
  simp only [mwHigherSpinSite, CertifiedGaps.piTensor_apply]
  rw [← e.prod_comp, Fintype.prod_sum_type]
  simp [mw_ring_split_basis_right]
  rw [CertifiedGaps.piTensor_apply, CertifiedGaps.piTensor_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [mw_ring_split_basis_left e x j, mw_ring_split_basis_left e y j]

/-- The concrete signed-field Hamiltonian of two independent site
sets with fixed uniform source has a factorized Gibbs partition. -/
theorem mw_split_ring_partition {V W S : Type} {D : Type*}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Fintype S] [DecidableEq S] [Fintype D]
    (e : V ⊕ W ≃ S) (q : ℕ) (s : V → D → V) (t : W → D → W) (J : D → ℝ) (β b : ℝ) :
    mwQuantumPartition (mw_finite_range_hermitian q (mwSplitRingShift e s t) J (fun _ => 1) b) β =
      mwQuantumPartition (mw_finite_range_hermitian q s J (fun _ => 1) b) β *
      mwQuantumPartition (mw_finite_range_hermitian q t J (fun _ => 1) b) β := by
  classical
  let κ := Fin (q + 1)
  let f := Matrix.reindexStarAlgEquiv ℂ ℂ (mw_ring_split_basis (ι := κ) e)
  let l := mw_ring_left_lift (ι := V → κ) (κ := W → κ)
  let r := mw_ring_right_lift (ι := V → κ) (κ := W → κ)
  let A := mwFiniteRangeHamiltonian q s J (fun _ => 1) b
  let B := mwFiniteRangeHamiltonian q t J (fun _ => 1) b
  let H := mwFiniteRangeHamiltonian q (mwSplitRingShift e s t) J (fun _ => 1) b
  have hL (i : V) (M : Matrix κ κ ℂ) : f (mwHigherSpinSite (e (Sum.inl i)) M) =
      l (mwHigherSpinSite i M) := mw_ring_split_site_left e q i M
  have hR (i : W) (M : Matrix κ κ ℂ) : f (mwHigherSpinSite (e (Sum.inr i)) M) =
      r (mwHigherSpinSite i M) := mw_ring_split_site_right e q i M
  have hSum (g : S → Matrix ((V → κ) × (W → κ)) ((V → κ) × (W → κ)) ℂ) :
      ∑ x, g x = (∑ i : V, g (e (Sum.inl i))) + ∑ i : W, g (e (Sum.inr i)) := by
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have hTensor : f H = l A + r B := by
    dsimp only [H, A, B, mwFiniteRangeHamiltonian, mwWeightedSignedHamiltonian]
    simp only [Fintype.sum_prod_type, map_add, map_sum, map_smul, map_neg, map_mul]
    rw [hSum, hSum]
    simp only [mwSplitRingShift, Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr, hL, hR]
    abel
  have hSplit : (A ⊗ₖ (1 : Matrix (W → κ) (W → κ) ℂ) +
        (1 : Matrix (V → κ) (V → κ) ℂ) ⊗ₖ B).IsHermitian := by
    change (l A + r B).IsHermitian
    rw [← hTensor]
    exact (Matrix.isHermitian_reindex_iff _).mpr
      (mw_finite_range_hermitian q (mwSplitRingShift e s t) J (fun _ => 1) b)
  have hRe : (Matrix.reindex (mw_ring_split_basis (ι := κ) e) (mw_ring_split_basis (ι := κ) e)
      H).IsHermitian := by
    change (f H).IsHermitian
    rw [hTensor]
    exact hSplit
  rw [← mw_ring_reindex_partition (mw_ring_split_basis (ι := κ) e)
    (mw_finite_range_hermitian q (mwSplitRingShift e s t) J (fun _ => 1) b) hRe β]
  have he : Matrix.reindex (mw_ring_split_basis (ι := κ) e) (mw_ring_split_basis (ι := κ) e) H =
      A ⊗ₖ (1 : Matrix (W → κ) (W → κ) ℂ) + (1 : Matrix (V → κ) (V → κ) ℂ) ⊗ₖ B := hTensor
  have hPart {C D : Matrix ((V → κ) × (W → κ)) ((V → κ) × (W → κ)) ℂ}
      (h : C = D) (hC : C.IsHermitian) (hD : D.IsHermitian) :
      mwQuantumPartition hC β = mwQuantumPartition hD β := by subst D; rfl
  rw [hPart he hRe hSplit]
  exact mw_quantum_partition_kronecker_sum (mw_finite_range_hermitian q s J (fun _ => 1) b)
    (mw_finite_range_hermitian q t J (fun _ => 1) b) hSplit β


private def mw_ring_join (m n : ℕ) [NeZero m] [NeZero n] [NeZero (m + n)] :
    ZMod m ⊕ ZMod n ≃ ZMod (m + n) :=
  (((ZMod.finEquiv m).symm.toEquiv.sumCongr (ZMod.finEquiv n).symm.toEquiv).trans
    finSumFinEquiv).trans (ZMod.finEquiv (m + n)).toEquiv

private theorem mw_ring_fin_equiv_val {n : ℕ} [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  cases n
  · exact (NeZero.ne 0 rfl).elim
  · rfl

private theorem mw_ring_fin_equiv_symm_val {n : ℕ} [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  simpa only [RingEquiv.apply_symm_apply] using
    (mw_ring_fin_equiv_val ((ZMod.finEquiv n).symm x)).symm

private theorem mw_ring_join_left_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod m) :
    (mw_ring_join m n (Sum.inl x)).val = x.val := by
  simp [mw_ring_join, mw_ring_fin_equiv_val, finSumFinEquiv_apply_left, mw_ring_fin_equiv_symm_val]

private theorem mw_ring_join_right_val {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)] (x : ZMod n) :
    (mw_ring_join m n (Sum.inr x)).val = m + x.val := by
  simp [mw_ring_join, mw_ring_fin_equiv_val, finSumFinEquiv_apply_right, mw_ring_fin_equiv_symm_val]

private theorem mw_ring_zmod_step_val {n : ℕ} [NeZero n] (x : ZMod n) (r : ℤ)
    (hLo : 0 ≤ (x.val : ℤ) + r) (hHi : (x.val : ℤ) + r < (n : ℤ)) :
    ((x + (r : ZMod n)).val : ℤ) = (x.val : ℤ) + r := by
  have he : x + (r : ZMod n) = (((x.val : ℤ) + r : ℤ) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id]
  rw [he, ZMod.val_intCast, Int.emod_eq_of_lt hLo hHi]

private theorem mw_ring_local_bad_count (n : ℕ) [NeZero n] (r : ℤ) :
    (Finset.univ.filter (fun x : ZMod n =>
      ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)))).card ≤ r.natAbs := by
  classical
  let S := Finset.univ.filter (fun x : ZMod n =>
    ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)))
  change S.card ≤ r.natAbs
  by_cases hr : 0 ≤ r
  · let T := Finset.Ico ((n : ℤ) - r) (n : ℤ)
    have h : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun x : ZMod n => (x.val : ℤ)) _
        (fun x _ y _ he => ZMod.val_injective n (by
          change (x.val : ℤ) = (y.val : ℤ) at he
          exact Int.ofNat_inj.mp he))
      intro x hx
      change (x.val : ℤ) ∈ T
      rw [Finset.mem_Ico]
      have hx₁ := (Finset.mem_filter.mp hx).2
      have hx₂ := ZMod.val_lt x
      omega
    refine h.trans ?_
    simp only [T, Int.card_Ico, sub_sub_cancel]
    omega
  · let T := Finset.Ico (0 : ℤ) (-r)
    have h : S.card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun x : ZMod n => (x.val : ℤ)) _
        (fun x _ y _ he => ZMod.val_injective n (by
          change (x.val : ℤ) = (y.val : ℤ) at he
          exact Int.ofNat_inj.mp he))
      intro x hx
      change (x.val : ℤ) ∈ T
      rw [Finset.mem_Ico]
      have hx₁ := (Finset.mem_filter.mp hx).2
      have hx₂ := ZMod.val_lt x
      omega
    refine h.trans ?_
    simp only [T, Int.card_Ico, sub_zero]
    omega

private theorem mw_ring_changed_target_count {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m + n)]
    (r : ℤ) :
    let e := mw_ring_join m n
    (Finset.univ.filter (fun x : ZMod (m + n) =>
      x + (r : ZMod (m + n)) ≠ e (Sum.map (fun u => u + (r : ZMod m))
        (fun v => v + (r : ZMod n)) (e.symm x)))).card ≤ 2 * r.natAbs := by
  classical
  let e := mw_ring_join m n
  let bad (x : ZMod (m + n)) :=
    x + (r : ZMod (m + n)) ≠
      e (Sum.map (fun u => u + (r : ZMod m)) (fun v => v + (r : ZMod n)) (e.symm x))
  let G (x : ZMod (m + n)) : ℕ := if bad x then 1 else 0
  have hLeft (x : ZMod m) (hx : bad (e (Sum.inl x))) :
      ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (m : ℤ)) := by
    rintro ⟨hl, hh⟩
    apply hx
    change e (Sum.inl x) + (r : ZMod (m + n)) =
      e (Sum.map (fun u => u + (r : ZMod m)) (fun v => v + (r : ZMod n))
        (e.symm (e (Sum.inl x))))
    rw [Equiv.symm_apply_apply, Sum.map_inl]
    apply ZMod.val_injective (m + n)
    apply Int.ofNat_inj.mp
    have hv : (e (Sum.inl x)).val = x.val := mw_ring_join_left_val x
    have hFull := mw_ring_zmod_step_val (e (Sum.inl x)) r
      (by rw [hv]; exact hl) (by rw [hv]; omega)
    have hTarget : (e (Sum.inl (x + (r : ZMod m)))).val = (x + (r : ZMod m)).val :=
      mw_ring_join_left_val _
    rw [hFull, hv, hTarget, mw_ring_zmod_step_val x r hl hh]
  have hRight (x : ZMod n) (hx : bad (e (Sum.inr x))) :
      ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)) := by
    rintro ⟨hl, hh⟩
    apply hx
    change e (Sum.inr x) + (r : ZMod (m + n)) =
      e (Sum.map (fun u => u + (r : ZMod m)) (fun v => v + (r : ZMod n))
        (e.symm (e (Sum.inr x))))
    rw [Equiv.symm_apply_apply, Sum.map_inr]
    apply ZMod.val_injective (m + n)
    apply Int.ofNat_inj.mp
    have hv : (e (Sum.inr x)).val = m + x.val := mw_ring_join_right_val x
    have hFull := mw_ring_zmod_step_val (e (Sum.inr x)) r
      (by rw [hv]; omega) (by rw [hv]; omega)
    have hTarget : (e (Sum.inr (x + (r : ZMod n)))).val = m + (x + (r : ZMod n)).val :=
      mw_ring_join_right_val _
    rw [hFull, hv, hTarget]
    push_cast
    rw [mw_ring_zmod_step_val x r hl hh]
    ring
  change (Finset.univ.filter bad).card ≤ _
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  change (∑ x, G x) ≤ _
  rw [← e.sum_comp G, Fintype.sum_sum_type]
  have hL : (∑ x : ZMod m, G (e (Sum.inl x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod m, G (e (Sum.inl x))) ≤
      (Finset.univ.filter (fun x : ZMod m =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (m : ℤ)))).card from ?_).trans
        (mw_ring_local_bad_count m r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inl x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hLeft x hx), le_refl]
      · simp [G, hx]
  have hR : (∑ x : ZMod n, G (e (Sum.inr x))) ≤ r.natAbs := by
    refine (show (∑ x : ZMod n, G (e (Sum.inr x))) ≤
      (Finset.univ.filter (fun x : ZMod n =>
        ¬ (0 ≤ (x.val : ℤ) + r ∧ (x.val : ℤ) + r < (n : ℤ)))).card from ?_).trans
        (mw_ring_local_bad_count n r)
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_le_sum fun x _ => by
      by_cases hx : bad (e (Sum.inr x))
      · simp only [G, ite_eq_left hx, ite_eq_left (hRight x hx), le_refl]
      · simp [G, hx]
  omega

private theorem mw_ring_log_partition_pos {V D : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] [Fintype D] (q : ℕ) (shift : V → D → V) (J : D → ℝ) (β b : ℝ) :
    0 < mwQuantumPartition (mw_finite_range_hermitian q shift J (fun _ => 1) b) β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Periodic rings with fixed uniform source have bounded additivity
defect. Only the bonds passing a cut can change their target. -/
theorem mw_periodic_ring_log_partition_defect {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    let g := mwPeriodicRingLogPartition q J r β b
    |g (m + n) - (g m + g n)| ≤
      (2 * |β| * mwHigherSpinCasimir q) * ∑ a, |J a| * (2 * (r a).natAbs : ℕ) := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero (m + n) := ⟨by omega⟩
  let e := mw_ring_join m n
  let s (x : ZMod m) (a : D) := x + (r a : ZMod m)
  let t (x : ZMod n) (a : D) := x + (r a : ZMod n)
  let full (x : ZMod (m + n)) (a : D) := x + (r a : ZMod (m + n))
  let cut := mwSplitRingShift e s t
  have hCut := congrArg Real.log (mw_split_ring_partition e q s t J β b)
  rw [Real.log_mul (mw_ring_log_partition_pos q s J β b).ne'
    (mw_ring_log_partition_pos q t J β b).ne'] at hCut
  have h := mw_retargeted_log_partition_bound q full cut J (fun _ => 1) β b
  dsimp only at h
  rw [hCut] at h
  have hMN : m + n ≠ 0 := by omega
  simp only [mwPeriodicRingLogPartition, dite_eq_right hm.ne', dite_eq_right hn.ne',
    dite_eq_right hMN]
  refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) ?_)
  · apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact_mod_cast (mw_ring_changed_target_count (m := m) (n := n) (r a))
  · unfold mwHigherSpinCasimir
    positivity

/-- The thermodynamic pressure of the arbitrary-spin, finite-range
periodic Heisenberg ring exists at each fixed uniform field. -/
theorem mw_periodic_ring_pressure_exists {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β b : ℝ) :
    ∃ p : ℝ, Tendsto (fun n : ℕ => mwFiniteRangePressure q
      (fun (x : ZMod (n + 1)) a => x + (r a : ZMod (n + 1))) J (fun _ => 1) β b)
      atTop (𝓝 p) := by
  let g := mwPeriodicRingLogPartition q J r β b
  let C := (2 * |β| * mwHigherSpinCasimir q) * ∑ a, |J a| * (2 * (r a).natAbs : ℕ)
  have hC : 0 ≤ C := by dsimp [C, mwHigherSpinCasimir]; positivity
  obtain ⟨p, hp⟩ := mw_almost_additive_ring_pressure g C hC
    (by simp [g, mwPeriodicRingLogPartition]) (mw_periodic_ring_log_partition_defect q J r β b)
  refine ⟨p, ?_⟩
  have hh := hp.comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ => g (n + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 p) at hh
  simpa only [g, mwPeriodicRingLogPartition, show ∀ n : ℕ, n + 1 ≠ 0 by omega,
    dite_false, mwFiniteRangePressure, ZMod.card] using hh

/-- At positive inverse temperature the actual thermodynamic pressure of
the uniformly sourced finite-range ring has zero derivative at zero. -/
theorem mw_periodic_ring_pressure_zero_field {D : Type*} [Fintype D]
    (q : ℕ) (J : D → ℝ) (r : D → ℤ) (β : ℝ) (hβ : 0 < β) :
    ∃ P : ℝ → ℝ,
      (∀ b, Tendsto (fun n : ℕ => mwFiniteRangePressure q
        (fun (x : ZMod (n + 1)) a => x + (r a : ZMod (n + 1))) J (fun _ => 1) β b)
        atTop (𝓝 (P b))) ∧ HasDerivAt P 0 0 := by
  classical
  choose P hP using (fun b => mw_periodic_ring_pressure_exists q J r β b)
  exact ⟨P, hP, mw_finite_range_ring_pressure_zero_derivative q J r id tendsto_id
    (fun _ _ => 1) (by simp) β hβ P 1 (by norm_num) (fun b _ => hP b)⟩


end Coelestis.CriticalPhenomena
