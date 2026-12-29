import Coelestis.Response.ClosedShellTDHFProjectorFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# RS-09 · Global autonomous closed-shell TDHF projector flow

In a finite orthonormal orbital basis, the closed-shell Fock commutator
with a Hermitian one-body Hamiltonian and real permutation-symmetric
two-electron integrals evolves a Hermitian idempotent density on the
whole real time axis. The solution is unique, and its Hermiticity,
projector identity, trace and Frobenius norm are preserved. A smooth
bounded truncation supplies the global evolution, and local invariant
restarts show that the latter always solves the original equation.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Metric Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator Topology NNReal

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

private theorem bounded_lipschitz_global_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (K L : ℝ≥0) (hLip : LipschitzWith K f) (hBound : ∀ x, ‖f x‖ ≤ L)
    (x₀ : E) : ∃ D : ℝ → E, D 0 = x₀ ∧ ∀ t, HasDerivAt D (f (D t)) t := by
  let R (T : ℝ) := |T| + 1
  have hRad (T : ℝ) : 0 < R T := by dsimp [R]; positivity
  have hCenter (T : ℝ) : 0 ∈ Ioo (-R T) (R T) := ⟨neg_neg_of_pos (hRad T), hRad T⟩
  have hWindow (T : ℝ) : ∃ D : ℝ → E, D 0 = x₀ ∧
      ∀ t ∈ Ioo (-R T) (R T), HasDerivAt D (f (D t)) t := by
    let a : ℝ≥0 := L * ⟨R T, (hRad T).le⟩
    have hPicard : IsPicardLindelof (fun (_ : ℝ) => f)
        (⟨0, Ioo_subset_Icc_self (hCenter T)⟩ : Icc (-R T) (R T)) x₀ a 0 L K := by
      apply IsPicardLindelof.of_time_independent (fun x _ => hBound x) hLip.lipschitzOnWith
      simp only [NNReal.coe_zero, sub_zero, zero_sub, neg_neg, max_self]
      change (L : ℝ) * R T ≤ (L : ℝ) * R T
      exact le_rfl
    obtain ⟨D, hStart, hD⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨D, hStart, fun t ht =>
      (hD t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose D hStart hD using hWindow
  have hAgree (T U t : ℝ) (ht : t ∈ Ioo (-R T) (R T)) (hu : t ∈ Ioo (-R U) (R U)) :
      D T t = D U t := by
    let a := max (-R T) (-R U)
    let b := min (R T) (R U)
    have hT : Ioo a b ⊆ Ioo (-R T) (R T) := by
      intro s hs
      exact ⟨(le_max_left _ _).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hU : Ioo a b ⊆ Ioo (-R U) (R U) := by
      intro s hs
      exact ⟨(le_max_right _ _).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hZero : 0 ∈ Ioo a b :=
      ⟨max_lt (hCenter T).1 (hCenter U).1, lt_min (hCenter T).2 (hCenter U).2⟩
    have hUnique := ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => univ)
      (fun _ _ => hLip.lipschitzOnWith) hZero
      (fun s hs => ⟨hD T s (hT hs), mem_univ _⟩)
      (fun s hs => ⟨hD U s (hU hs), mem_univ _⟩) ((hStart T).trans (hStart U).symm)
    exact hUnique ⟨max_lt ht.1 hu.1, lt_min ht.2 hu.2⟩
  have hOwn (t : ℝ) : t ∈ Ioo (-R t) (R t) := by
    constructor
    · have hAbs := neg_abs_le t
      dsimp [R]
      linarith
    · exact (le_abs_self t).trans_lt (lt_add_one _)
  refine ⟨fun t => D t t, hStart 0, fun t => ?_⟩
  refine (hD t t (hOwn t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (hOwn t).1 (hOwn t).2] with s hs
  exact hAgree s t s (hOwn s) hs

private theorem lipschitz_solution_germ
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) {K : ℝ≥0} (hLip : LipschitzWith K f)
    {t : ℝ} {D A : ℝ → E} (hStart : D t = A t)
    (hD : ∀ᶠ s in 𝓝 t, HasDerivAt D (f (D s)) s)
    (hA : ∀ᶠ s in 𝓝 t, HasDerivAt A (f (A s)) s) :
    D =ᶠ[𝓝 t] A :=
  ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => univ)
    (Eventually.of_forall fun _ => hLip.lipschitzOnWith)
    (hD.mono fun _ hs => ⟨hs, mem_univ _⟩)
    (hA.mono fun _ hs => ⟨hs, mem_univ _⟩) hStart

private abbrev Mat (o v : Type*) := Matrix (o ⊕ v) (o ⊕ v) ℂ

private noncomputable def matrixAdjoint : Mat o v →L[ℝ] Mat o v :=
  LinearMap.toContinuousLinearMap (conjTransposeLinearEquiv (o ⊕ v) (o ⊕ v) ℝ ℂ).toLinearMap

private noncomputable def matrixTrace : Mat o v →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (traceLinearMap (o ⊕ v) ℝ ℂ)

private noncomputable def normSquare (X : Mat o v) : ℝ := (trace (X * Xᴴ)).re

private noncomputable def frobeniusNorm (X : Mat o v) : ℝ :=
  @norm _ (Matrix.frobeniusNormedAddCommGroup (m := o ⊕ v) (n := o ⊕ v) (α := ℂ)).toNorm X

omit [DecidableEq o] [DecidableEq v] in
private theorem normSquare_eq (X : Mat o v) : normSquare X = frobeniusNorm X ^ 2 := by
  have h : ((frobeniusNorm X : ℂ) ^ 2) = trace (X * Xᴴ) :=
    Matrix.frobenius_norm_sq_eq_trace X
  rw [← Complex.ofReal_pow] at h
  exact (congrArg Complex.re h).symm

omit [DecidableEq o] [DecidableEq v] in
private theorem frobeniusNorm_nonneg (X : Mat o v) : 0 ≤ frobeniusNorm X := by
  have hFormula : frobeniusNorm X =
      (∑ i, ∑ j, ‖X i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := Matrix.frobenius_norm_def X
  rw [hFormula]
  positivity

private theorem normSquare_smooth : ContDiff ℝ 1 (normSquare (o := o) (v := v)) := by
  let A : Mat o v →L[ℝ] Mat o v := matrixAdjoint
  let T : Mat o v →L[ℝ] ℂ := matrixTrace
  have hAdj : ContDiff ℝ 1 (fun X : Mat o v => A X) := A.contDiff
  have hMul : ContDiff ℝ 1 (fun X : Mat o v => X * A X) :=
    contDiff_id.mul hAdj
  exact Complex.reCLM.contDiff.comp (T.contDiff.comp hMul)

private theorem global_field_smooth (h : Mat o v)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) : ContDiff ℝ 1 (closedShellTDHFField h g) := by
  let G : Mat o v →ₗ[ℝ] Mat o v :=
    { toFun := closedShellTwoElectron (fun p q r s => (g p q r s : ℂ))
      map_add' := fun A B => by
        ext p q
        simp only [closedShellTwoElectron, Matrix.of_apply, Matrix.add_apply, add_mul,
          Finset.sum_add_distrib]
      map_smul' := fun a A => by
        ext p q
        simp only [closedShellTwoElectron, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply,
          smul_mul_assoc, Finset.smul_sum] }
  let Gc : Mat o v →L[ℝ] Mat o v := LinearMap.toContinuousLinearMap G
  have hF : ContDiff ℝ 1 (fun X : Mat o v => h + Gc X) :=
    contDiff_const.add Gc.contDiff
  exact ((hF.mul contDiff_id).sub (contDiff_id.mul hF)).const_smul (-Complex.I)

/-- All-real-time unique evolution under the actual autonomous closed-shell
TDHF commutator, with the occupied projector and its norm preserved. -/
theorem closedShellTDHF_global_projector_flow
    (h : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hh : h.IsHermitian) (hg : IsRealERI g)
    (hHerm : D₀.IsHermitian) (hIdem : D₀ * D₀ = D₀) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
      D 0 = D₀ ∧
      (∀ t, HasDerivAt D (closedShellTDHFField h g (D t)) t ∧
        (D t).IsHermitian ∧ D t * D t = D t ∧ trace (D t) = trace D₀ ∧
        (open scoped Matrix.Norms.Frobenius in ‖D t‖ = ‖D₀‖)) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
        D' 0 = D₀ →
        (∀ t, HasDerivAt D' (closedShellTDHFField h g (D' t)) t) → D' = D) := by
  let f := closedShellTDHFField h g
  let Good (X : Mat o v) := X.IsHermitian ∧ X * X = X ∧ trace X = trace D₀
  have hGood₀ : Good D₀ := ⟨hHerm, hIdem, rfl⟩
  have hSquareGood (X : Mat o v) (hX : Good X) : normSquare X = (trace D₀).re := by
    have hAdj : Xᴴ = X := hX.1
    unfold normSquare
    rw [hAdj, hX.2.1, hX.2.2]
  let bump : ContDiffBump (0 : ℝ) :=
    { rIn := |normSquare D₀| + 1
      rOut := |normSquare D₀| + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let cut (X : Mat o v) := bump (normSquare X) • f X
  have hNear (X : Mat o v) (hX : Good X) : cut =ᶠ[𝓝 X] f := by
    have hB : normSquare X ∈ ball (0 : ℝ) bump.rIn := by
      rw [mem_ball, Real.dist_eq, sub_zero, hSquareGood X hX, ← hSquareGood D₀ hGood₀]
      change |normSquare D₀| < |normSquare D₀| + 1
      linarith
    have hComp : Tendsto normSquare (𝓝 X) (𝓝 (normSquare X)) :=
      (normSquare_smooth (o := o) (v := v)).continuous.continuousAt.tendsto
    filter_upwards [hComp.eventually (bump.eventuallyEq_one_of_mem_ball hB)] with Y hY
    change bump (normSquare Y) = 1 at hY
    simp [cut, hY]
  have hActual (X : Mat o v) (hX : Good X) : cut X = f X := (hNear X hX).self_of_nhds
  have hSmooth : ContDiff ℝ 1 cut :=
    (bump.contDiff.comp normSquare_smooth).smul (global_field_smooth h g)
  have hCompact : HasCompactSupport cut := by
    let B := Real.sqrt (Fintype.card (o ⊕ v)) * Real.sqrt bump.rOut
    have hSubset : Function.support cut ⊆ closedBall (0 : Mat o v) B := by
      intro X hX
      have hNZ : bump (normSquare X) ≠ 0 := by
        intro hZero
        exact hX (by simp [cut, hZero])
      have hScore : normSquare X < bump.rOut := by
        have hDist : dist (normSquare X) (0 : ℝ) < bump.rOut :=
          lt_of_not_ge (fun hGe => hNZ (bump.zero_of_le_dist hGe))
        rw [Real.dist_eq, sub_zero] at hDist
        exact (le_abs_self _).trans_lt hDist
      have hNorm : frobeniusNorm X ≤ Real.sqrt bump.rOut := by
        rw [normSquare_eq] at hScore
        apply (sq_le_sq₀ (frobeniusNorm_nonneg X) (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt bump.rOut_pos.le]
        exact hScore.le
      rw [mem_closedBall, dist_zero_right]
      refine (linfty_opNorm_le_sqrt_card_mul_frobenius_norm X).trans ?_
      exact mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _)
    exact (isCompact_closedBall (0 : Mat o v) B).of_isClosed_subset isClosed_closure
      (closure_minimal hSubset isClosed_closedBall)
  obtain ⟨K, hLip⟩ := hSmooth.lipschitzWith_of_hasCompactSupport hCompact (by norm_num)
  obtain ⟨L, hL⟩ := hCompact.exists_bound_of_continuous hSmooth.continuous
  let Lnn : ℝ≥0 := ⟨max L 0, le_max_right _ _⟩
  obtain ⟨D, hStart, hD⟩ := bounded_lipschitz_global_solution cut K Lnn hLip
    (fun X => (hL X).trans (le_max_left _ _)) D₀
  have hContinuous : Continuous D :=
    continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hPreserve : ∀ t, Good (D t) := by
    let S : Set ℝ := {t | Good (D t)}
    have hClosed : IsClosed S := by
      exact (isClosed_eq (matrixAdjoint.continuous.comp hContinuous) hContinuous).inter
        ((isClosed_eq (hContinuous.mul hContinuous) hContinuous).inter
          (isClosed_eq (matrixTrace.continuous.comp hContinuous) continuous_const))
    have hOpen : IsOpen S := by
      refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
      obtain ⟨A, ε, hε, hA₀, hA, _⟩ :=
        closedShellTDHF_local_projector_flow h g (D t) hh hg ht.1 ht.2.1
      have hShift : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ => s - t) := by fun_prop
        simpa only [sub_self] using hc.tendsto t
      have hWindow : ∀ᶠ s in 𝓝 t, s - t ∈ Ioo (-ε) ε :=
        hShift.eventually (Ioo_mem_nhds (neg_neg_of_pos hε) hε)
      have hGoodA : ∀ᶠ s in 𝓝 t, Good (A (s - t)) := by
        filter_upwards [hWindow] with s hs
        exact ⟨(hA _ hs).2.1, (hA _ hs).2.2.1, (hA _ hs).2.2.2.trans ht.2.2⟩
      have hDerivA : ∀ᶠ s in 𝓝 t,
          HasDerivAt (fun u => A (u - t)) (cut (A (s - t))) s := by
        filter_upwards [hWindow, hGoodA] with s hs hgA
        rw [hActual _ hgA]
        have hShiftDeriv : HasDerivAt (fun u : ℝ => u - t) 1 s :=
          (hasDerivAt_id s).sub_const t
        have hDeriv := (hA _ hs).1.scomp s hShiftDeriv
        have hCoeff : (1 : ℝ) • closedShellTDHFField h g (A (s - t)) = f (A (s - t)) :=
          one_smul ℝ _
        rw [hCoeff] at hDeriv
        exact hDeriv
      have hInitial : D t = A (t - t) := by simpa only [sub_self] using hA₀.symm
      filter_upwards [lipschitz_solution_germ cut hLip hInitial
        (Eventually.of_forall hD) hDerivA, hGoodA] with s hEq hs
      change Good (D s)
      exact hEq.symm ▸ hs
    have hAll : S = univ :=
      IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨0, by change Good (D 0); rwa [hStart]⟩
    intro t
    exact (show t ∈ S by rw [hAll]; trivial)
  refine ⟨D, hStart, ?_, ?_⟩
  · intro t
    have hShape := hPreserve t
    refine ⟨?_, hShape.1, hShape.2.1, hShape.2.2, ?_⟩
    · change HasDerivAt D (f (D t)) t
      rw [← hActual _ hShape]
      exact hD t
    · have hSq : frobeniusNorm (D t) ^ 2 = frobeniusNorm D₀ ^ 2 := by
        rw [← normSquare_eq, ← normSquare_eq, hSquareGood _ hShape, hSquareGood _ hGood₀]
      change frobeniusNorm (D t) = frobeniusNorm D₀
      exact (sq_eq_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp hSq
  · intro D' hD'₀ hD'
    let U : Set ℝ := {t | D' t = D t}
    have hContinuous' : Continuous D' :=
      continuous_iff_continuousAt.mpr fun t => (hD' t).continuousAt
    have hClosed : IsClosed U := isClosed_eq hContinuous' hContinuous
    have hOpen : IsOpen U := by
      refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
      have hInitial : D' t = D t := ht
      have hT : Good (D' t) := by rw [hInitial]; exact hPreserve t
      have hAux := (hContinuous'.continuousAt (x := t)).tendsto.eventually (hNear _ hT)
      have hLocal : ∀ᶠ s in 𝓝 t, HasDerivAt D' (cut (D' s)) s := by
        filter_upwards [hAux] with s hs
        change cut (D' s) = f (D' s) at hs
        rw [hs]
        exact hD' s
      exact lipschitz_solution_germ cut hLip hInitial hLocal (Eventually.of_forall hD)
    have hAll : U = univ :=
      IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨0, hD'₀.trans hStart.symm⟩
    funext t
    exact (show t ∈ U by rw [hAll]; trivial)

end Coelestis.Response
