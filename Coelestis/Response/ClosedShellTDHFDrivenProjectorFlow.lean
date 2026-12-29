import Coelestis.Response.ClosedShellTDHFProjectorFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# RS-09 · Global driven closed-shell projector flow

In a finite orthonormal orbital basis, a continuous Hermitian
one-body drive and time-independent real permutation-symmetric ERIs
determine the unique all-time trajectory under the actual MF-03
closed-shell Fock commutator. An initial Hermitian idempotent stays
Hermitian and idempotent, conserving trace and Frobenius norm. The
proof cuts off large matrix states, uses state-derivative estimates
uniform on compact time windows, and shows the cutoff is inactive
on the resulting projector trajectory.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Filter Metric Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator Topology NNReal

namespace Coelestis.Response

open private flowFock flowFock_contDiff flowField_adjoint commutator_defect_product_rule from
  Coelestis.Response.ClosedShellTDHFProjectorFlow

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

private theorem ode_global_of_window_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E → E) (hCont : ∀ x, Continuous (fun t => f t x))
    (hBound : ∀ R > 0, ∃ K L : ℝ≥0,
      (∀ t ∈ Icc (-R) R, LipschitzWith K (f t)) ∧
      ∀ t ∈ Icc (-R) R, ∀ x, ‖f t x‖ ≤ L)
    (x₀ : E) : ∃ D : ℝ → E, D 0 = x₀ ∧ ∀ t, HasDerivAt D (f t (D t)) t := by
  let R (T : ℝ) := |T| + 1
  have hRad (T : ℝ) : 0 < R T := by dsimp [R]; positivity
  have hCenter (T : ℝ) : 0 ∈ Ioo (-R T) (R T) := ⟨neg_neg_of_pos (hRad T), hRad T⟩
  have hWindow (T : ℝ) : ∃ U : ℝ → E, U 0 = x₀ ∧
      ∀ t ∈ Ioo (-R T) (R T), HasDerivAt U (f t (U t)) t := by
    obtain ⟨K, L, hK, hL⟩ := hBound (R T) (hRad T)
    let a : ℝ≥0 := L * ⟨R T, (hRad T).le⟩
    have hPicard : IsPicardLindelof f
        (⟨0, Ioo_subset_Icc_self (hCenter T)⟩ : Icc (-R T) (R T)) x₀ a 0 L K := by
      refine ⟨fun s hs => (hK s hs).lipschitzOnWith, fun x _ => (hCont x).continuousOn,
        fun s hs x _ => hL s hs x, ?_⟩
      simp only [NNReal.coe_zero, sub_zero, zero_sub, neg_neg, max_self]
      change (L : ℝ) * R T ≤ (L : ℝ) * R T
      exact le_rfl
    obtain ⟨U, hStart, hD⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨U, hStart, fun t ht =>
      (hD t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose U hStart hD using hWindow
  have hAgree (T V t : ℝ) (ht : t ∈ Ioo (-R T) (R T)) (hv : t ∈ Ioo (-R V) (R V)) :
      U T t = U V t := by
    let a := max (-R T) (-R V)
    let b := min (R T) (R V)
    have hT : Ioo a b ⊆ Ioo (-R T) (R T) := by
      intro s hs
      exact ⟨(le_max_left _ _).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
    have hV : Ioo a b ⊆ Ioo (-R V) (R V) := by
      intro s hs
      exact ⟨(le_max_right _ _).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have hZero : 0 ∈ Ioo a b :=
      ⟨max_lt (hCenter T).1 (hCenter V).1, lt_min (hCenter T).2 (hCenter V).2⟩
    obtain ⟨K, _, hLip, _⟩ := hBound (R T) (hRad T)
    have hUnique := ODE_solution_unique_of_mem_Ioo (v := f) (s := fun _ => univ)
      (fun s hs => (hLip s (Ioo_subset_Icc_self (hT hs))).lipschitzOnWith) hZero
      (fun s hs => ⟨hD T s (hT hs), mem_univ _⟩)
      (fun s hs => ⟨hD V s (hV hs), mem_univ _⟩) ((hStart T).trans (hStart V).symm)
    exact hUnique ⟨max_lt ht.1 hv.1, lt_min ht.2 hv.2⟩
  have hOwn (t : ℝ) : t ∈ Ioo (-R t) (R t) := by
    constructor
    · have hAbs := neg_abs_le t
      dsimp [R]
      linarith
    · exact (le_abs_self t).trans_lt (lt_add_one _)
  refine ⟨fun t => U t t, hStart 0, fun t => ?_⟩
  refine (hD t t (hOwn t)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (hOwn t).1 (hOwn t).2] with s hs
  exact hAgree s t s (hOwn s) hs

private theorem ode_germ_of_window_lipschitz
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (hLip : ∀ R > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc (-R) R, LipschitzWith K (f t))
    {t : ℝ} {D A : ℝ → E} (hStart : D t = A t)
    (hD : ∀ᶠ s in 𝓝 t, HasDerivAt D (f s (D s)) s)
    (hA : ∀ᶠ s in 𝓝 t, HasDerivAt A (f s (A s)) s) :
    D =ᶠ[𝓝 t] A := by
  let R := |t| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨K, hK⟩ := hLip R hR
  have ht : t ∈ Ioo (-R) R := by
    have hp := le_abs_self t
    have hn := neg_abs_le t
    dsimp [R]
    constructor <;> linarith
  have hK' : ∀ᶠ s in 𝓝 t, LipschitzOnWith K (f s) univ := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (hK s hs).lipschitzOnWith
  exact ODE_solution_unique_of_eventually (v := f) (s := fun _ => univ) hK'
    (hD.mono fun _ hs => ⟨hs, mem_univ _⟩)
    (hA.mono fun _ hs => ⟨hs, mem_univ _⟩) hStart

private theorem ode_unique_all
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (hLip : ∀ R > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc (-R) R, LipschitzWith K (f t))
    {D A : ℝ → E} (hStart : D 0 = A 0)
    (hD : ∀ t, HasDerivAt D (f t (D t)) t)
    (hA : ∀ t, HasDerivAt A (f t (A t)) t) : D = A := by
  let S : Set ℝ := {t | D t = A t}
  have hClosed : IsClosed S := isClosed_eq
    (continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt)
    (continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt)
  have hOpen : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ ht =>
    ode_germ_of_window_lipschitz f hLip ht (Eventually.of_forall hD) (Eventually.of_forall hA)
  have hAll : S = univ := IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨0, hStart⟩
  funext t
  exact (show t ∈ S by rw [hAll]; trivial)

private theorem compact_window_state_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (h : ℝ → E) (hh : Continuous h) (B : E × E → E) (hB : ContDiff ℝ 1 B)
    (r : ℝ) (hSupport : ∀ H X, X ∉ closedBall (0 : E) r → B (H, X) = 0)
    (R : ℝ) :
    ∃ K L : ℝ≥0, (∀ t ∈ Icc (-R) R, LipschitzWith K (fun X => B (h t, X))) ∧
      ∀ t ∈ Icc (-R) R, ∀ X, ‖B (h t, X)‖ ≤ L := by
  let S := Icc (-R) R ×ˢ closedBall (0 : E) r
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  let arg (p : ℝ × E) : E × E := (h p.1, p.2)
  have hArg : Continuous arg := (hh.comp continuous_fst).prodMk continuous_snd
  obtain ⟨K₀, hK⟩ := hS.exists_bound_of_continuousOn
    ((hB.continuous_fderiv one_ne_zero).comp hArg).continuousOn
  obtain ⟨L₀, hL⟩ := hS.exists_bound_of_continuousOn (hB.continuous.comp hArg).continuousOn
  let K : ℝ≥0 := ⟨max K₀ 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  have hPartial (t : ℝ) (X : E) :
      HasFDerivAt (fun Y => B (h t, Y))
        ((fderiv ℝ B (h t, X)).comp (ContinuousLinearMap.inr ℝ E E)) X :=
    ((hB.differentiable one_ne_zero (h t, X)).hasFDerivAt).comp X
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (h t) X)
  refine ⟨K, L, fun t ht => ?_, fun t ht X => ?_⟩
  · apply lipschitzWith_of_nnNorm_fderiv_le (fun X => (hPartial t X).differentiableAt)
    intro X
    change ‖fderiv ℝ (fun Y => B (h t, Y)) X‖ ≤ max K₀ 0
    by_cases hX : X ∈ closedBall (0 : E) r
    · rw [(hPartial t X).fderiv]
      calc
        _ ≤ ‖fderiv ℝ B (h t, X)‖ * ‖ContinuousLinearMap.inr ℝ E E‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖fderiv ℝ B (h t, X)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ E E)
        _ ≤ max K₀ 0 := (hK (t, X) ⟨ht, hX⟩).trans (le_max_left _ _)
    · have hNear : ∀ᶠ Y in 𝓝 X, Y ∉ closedBall (0 : E) r :=
        isClosed_closedBall.isOpen_compl.mem_nhds hX
      have hEq : (fun Y => B (h t, Y)) =ᶠ[𝓝 X] (fun _ => 0) :=
        hNear.mono (fun Y hY => hSupport (h t) Y hY)
      rw [hEq.fderiv_eq, fderiv_const_apply, norm_zero]
      exact le_max_right _ _
  · change ‖B (h t, X)‖ ≤ max L₀ 0
    by_cases hX : X ∈ closedBall (0 : E) r
    · exact (hL (t, X) ⟨ht, hX⟩).trans (le_max_left _ _)
    · rw [hSupport _ _ hX, norm_zero]
      exact le_max_right _ _

private abbrev M (o v : Type*) := Matrix (o ⊕ v) (o ⊕ v) ℂ

private noncomputable def adjointCLM : M o v →L[ℝ] M o v :=
  LinearMap.toContinuousLinearMap (conjTransposeLinearEquiv (o ⊕ v) (o ⊕ v) ℝ ℂ).toLinearMap

private noncomputable def traceCLM : M o v →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (traceLinearMap (o ⊕ v) ℝ ℂ)

private noncomputable def projectorSize (X : M o v) : ℝ := (trace (X * Xᴴ)).re

private noncomputable def frob (X : M o v) : ℝ :=
  @norm _ (Matrix.frobeniusNormedAddCommGroup (m := o ⊕ v) (n := o ⊕ v) (α := ℂ)).toNorm X

omit [DecidableEq o] [DecidableEq v] in
private theorem projectorSize_eq (X : M o v) : projectorSize X = frob X ^ 2 := by
  have h : ((frob X : ℂ) ^ 2) = trace (X * Xᴴ) := Matrix.frobenius_norm_sq_eq_trace X
  rw [← Complex.ofReal_pow] at h
  exact (congrArg Complex.re h).symm

omit [DecidableEq o] [DecidableEq v] in
private theorem frob_nonneg (X : M o v) : 0 ≤ frob X := by
  have hFormula : frob X =
      (∑ i, ∑ j, ‖X i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := Matrix.frobenius_norm_def X
  rw [hFormula]
  positivity

private theorem projectorSize_contDiff : ContDiff ℝ 1 (projectorSize (o := o) (v := v)) := by
  let A : M o v →L[ℝ] M o v := adjointCLM
  let T : M o v →L[ℝ] ℂ := traceCLM
  have hAdj : ContDiff ℝ 1 (fun X : M o v => A X) := A.contDiff
  have hMul : ContDiff ℝ 1 (fun X : M o v => X * A X) := contDiff_id.mul hAdj
  exact Complex.reCLM.contDiff.comp (T.contDiff.comp hMul)

private theorem driven_field_contDiff
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    ContDiff ℝ 1 (fun p : M o v × M o v => closedShellTDHFField p.1 g p.2) := by
  have hF₀ := flowFock_contDiff (0 : M o v) g
  have hF : ContDiff ℝ 1 (fun p : M o v × M o v => p.1 + flowFock 0 g p.2) :=
    contDiff_fst.add (hF₀.comp contDiff_snd)
  have hFock : (fun p : M o v × M o v => p.1 + flowFock 0 g p.2) =
      fun p => flowFock p.1 g p.2 := by
    funext p
    simp only [flowFock, closedShellFock, zero_add]
  rw [hFock] at hF
  exact ((hF.mul contDiff_snd).sub (contDiff_snd.mul hF)).const_smul (-Complex.I)

private noncomputable def commutatorCLM (A : M o v) : M o v →L[ℝ] M o v :=
  ContinuousLinearMap.mul ℝ (M o v) A -
    (ContinuousLinearMap.mul ℝ (M o v)).flip A

private theorem commutator_window_lipschitz {A : ℝ → M o v} (hA : Continuous A) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ t ∈ Icc (-R) R, LipschitzWith K (commutatorCLM (A t)) := by
  have hNorm : Continuous (fun t => ‖A t‖) := hA.norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hNorm.continuousOn
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨⟨2 * B, mul_nonneg (by norm_num) hB⟩, fun t ht => ?_⟩
  have hBound : ‖A t‖ ≤ B := by
    have hCt : ‖A t‖ ≤ C := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hC t ht
    exact hCt.trans (le_max_left _ _)
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖A t * (X - Y) - (X - Y) * A t‖ ≤ (2 * B) * ‖X - Y‖
  calc
    _ ≤ ‖A t * (X - Y)‖ + ‖(X - Y) * A t‖ := norm_sub_le _ _
    _ ≤ ‖A t‖ * ‖X - Y‖ + ‖X - Y‖ * ‖A t‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ B * ‖X - Y‖ + ‖X - Y‖ * B :=
      add_le_add (mul_le_mul_of_nonneg_right hBound (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hBound (norm_nonneg _))
    _ = (2 * B) * ‖X - Y‖ := by ring

/-- The actual nonautonomous finite closed-shell equation has one all-time
trajectory through the initial projector. The projector, trace and
Frobenius norm are preserved, with only continuity of the one-body drive. -/
theorem closedShellTDHF_driven_projector_flow
    (h : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hContinuous : Continuous h) (hHermitian : ∀ t, (h t).IsHermitian)
    (hERI : IsRealERI g)
    (hHerm : D₀.IsHermitian) (hIdem : D₀ * D₀ = D₀) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
      D 0 = D₀ ∧
      (∀ t, HasDerivAt D (closedShellTDHFField (h t) g (D t)) t ∧
        (D t).IsHermitian ∧ D t * D t = D t ∧ trace (D t) = trace D₀ ∧
        (open scoped Matrix.Norms.Frobenius in ‖D t‖ = ‖D₀‖)) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
        D' 0 = D₀ →
        (∀ t, HasDerivAt D' (closedShellTDHFField (h t) g (D' t)) t) → D' = D) := by
  let f (t : ℝ) := closedShellTDHFField (h t) g
  let b : ContDiffBump (0 : ℝ) :=
    { rIn := |projectorSize D₀| + 1
      rOut := |projectorSize D₀| + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let B (p : M o v × M o v) := b (projectorSize p.2) • closedShellTDHFField p.1 g p.2
  let cut (t : ℝ) (X : M o v) := B (h t, X)
  have hSmooth : ContDiff ℝ 1 B :=
    (b.contDiff.comp (projectorSize_contDiff.comp contDiff_snd)).smul (driven_field_contDiff g)
  let r := Real.sqrt (Fintype.card (o ⊕ v)) * Real.sqrt b.rOut
  have hSupport (H X : M o v) (hX : X ∉ closedBall (0 : M o v) r) : B (H, X) = 0 := by
    by_contra hNZ
    have hBNonzero : b (projectorSize X) ≠ 0 := by
      intro hz
      exact hNZ (by simp [B, hz])
    have hDist : dist (projectorSize X) (0 : ℝ) < b.rOut :=
      lt_of_not_ge (fun hLe => hBNonzero (b.zero_of_le_dist hLe))
    rw [Real.dist_eq, sub_zero] at hDist
    have hSize : projectorSize X ≤ b.rOut := ((le_abs_self _).trans_lt hDist).le
    have hNorm : frob X ≤ Real.sqrt b.rOut := by
      apply (sq_le_sq₀ (frob_nonneg X) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt b.rOut_pos.le, ← projectorSize_eq]
      exact hSize
    apply hX
    rw [mem_closedBall, dist_zero_right]
    exact (linfty_opNorm_le_sqrt_card_mul_frobenius_norm X).trans
      (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _))
  have hTime (X : M o v) : Continuous (fun t => cut t X) :=
    hSmooth.continuous.comp (hContinuous.prodMk continuous_const)
  have hWindow (R : ℝ) (_ : 0 < R) :=
    compact_window_state_bounds h hContinuous B hSmooth r hSupport R
  have hLip : ∀ R > 0, ∃ K : ℝ≥0, ∀ t ∈ Icc (-R) R, LipschitzWith K (cut t) := by
    intro R hR
    obtain ⟨K, _, hK, _⟩ := hWindow R hR
    exact ⟨K, hK⟩
  obtain ⟨D, hStart, hD⟩ := ode_global_of_window_bounds cut hTime hWindow D₀
  have hDCont : Continuous D :=
    continuous_iff_continuousAt.mpr fun t => (hD t).continuousAt
  have hSizeAdjoint (X : M o v) : projectorSize Xᴴ = projectorSize X := by
    simp only [projectorSize, conjTranspose_conjTranspose]
    rw [trace_mul_comm]
  have hCutAdjoint (t : ℝ) (X : M o v) : (cut t X)ᴴ = cut t Xᴴ := by
    change (b (projectorSize X) • closedShellTDHFField (h t) g X)ᴴ =
      b (projectorSize Xᴴ) • closedShellTDHFField (h t) g Xᴴ
    rw [conjTranspose_smul, star_trivial, hSizeAdjoint,
      flowField_adjoint (h t) (hHermitian t) g hERI]
  have hAdjStart : (D 0)ᴴ = D₀ := by rw [hStart]; exact hHerm
  have hAdjDeriv (t : ℝ) :
      HasDerivAt (fun s => (D s)ᴴ) (cut t ((D t)ᴴ)) t := by
    let A : M o v →L[ℝ] M o v := adjointCLM
    have hAd := A.hasFDerivAt.comp_hasDerivAt t (hD t)
    change HasDerivAt (fun s => (D s)ᴴ) (cut t (D t))ᴴ t at hAd
    rw [hCutAdjoint t (D t)] at hAd
    exact hAd
  have hAdj := ode_unique_all cut hLip (hAdjStart.trans hStart.symm) hAdjDeriv hD
  have hHermAll (t : ℝ) : (D t).IsHermitian := congrFun hAdj t
  let A (t : ℝ) : M o v := b (projectorSize (D t)) •
    ((-Complex.I) • flowFock (h t) g (D t))
  have hFockContinuous : Continuous (fun t => flowFock (h t) g (D t)) := by
    have hEq : (fun t => flowFock (h t) g (D t)) =
        fun t => h t + flowFock 0 g (D t) := by
      funext t
      simp only [flowFock, closedShellFock, zero_add]
    rw [hEq]
    exact hContinuous.add ((flowFock_contDiff (0 : M o v) g).continuous.comp hDCont)
  have hGenerator : Continuous (fun t => (-Complex.I) • flowFock (h t) g (D t)) :=
    hFockContinuous.fun_const_smul (-Complex.I)
  have hA : Continuous A :=
    (b.continuous.comp (projectorSize_contDiff.continuous.comp hDCont)).smul hGenerator
  have hComm (t : ℝ) : cut t (D t) = A t * D t - D t * A t := by
    change b (projectorSize (D t)) •
      ((-Complex.I) • (flowFock (h t) g (D t) * D t - D t * flowFock (h t) g (D t))) = _
    simp only [A, smul_mul_assoc, mul_smul_comm, smul_sub]
  let defect (t : ℝ) := D t * D t - D t
  let c (t : ℝ) (X : M o v) := commutatorCLM (A t) X
  have hDefectStart : defect 0 = 0 := by simp only [defect, hStart, hIdem, sub_self]
  have hDefect (t : ℝ) : HasDerivAt defect (c t (defect t)) t := by
    have hDeriv := ((hD t).fun_mul (hD t)).fun_sub (hD t)
    rw [hComm t] at hDeriv
    have hCoeff : (A t * D t - D t * A t) * D t + D t * (A t * D t - D t * A t) -
        (A t * D t - D t * A t) = c t (defect t) :=
      commutator_defect_product_rule (A t) (D t)
    rw [hCoeff] at hDeriv
    exact hDeriv
  have hZeroDefect (t : ℝ) : HasDerivAt (fun _ : ℝ => (0 : M o v)) (c t 0) t := by
    change HasDerivAt (fun _ : ℝ => (0 : M o v)) (commutatorCLM (A t) 0) t
    rw [map_zero]
    exact hasDerivAt_const t _
  have hDefectZero := ode_unique_all c (fun R _ => commutator_window_lipschitz hA R)
    hDefectStart hDefect hZeroDefect
  have hIdemAll (t : ℝ) : D t * D t = D t := sub_eq_zero.mp (congrFun hDefectZero t)
  have hTraceDeriv (t : ℝ) : HasDerivAt (fun s => trace (D s)) (0 : ℂ) t := by
    let T : M o v →L[ℝ] ℂ := traceCLM
    have hTr := T.hasFDerivAt.comp_hasDerivAt t (hD t)
    change HasDerivAt (fun s => trace (D s)) (trace (cut t (D t))) t at hTr
    rw [hComm, trace_sub, trace_mul_comm, sub_self] at hTr
    exact hTr
  have hTraceAll (t : ℝ) : trace (D t) = trace D₀ := by
    rw [← hStart]
    exact is_const_of_deriv_eq_zero (fun s => (hTraceDeriv s).differentiableAt)
      (fun s => (hTraceDeriv s).deriv) t 0
  have hSizeAll (t : ℝ) : projectorSize (D t) = projectorSize D₀ := by
    have hAd : (D t)ᴴ = D t := hHermAll t
    unfold projectorSize
    rw [hAd, hIdemAll, hTraceAll, show D₀ᴴ = D₀ from hHerm, hIdem]
  have hNear (t : ℝ) : ∀ᶠ X in 𝓝 (D t), b (projectorSize X) = 1 := by
    have hInside : projectorSize (D t) ∈ ball (0 : ℝ) b.rIn := by
      rw [mem_ball, Real.dist_eq, sub_zero, hSizeAll]
      change |projectorSize D₀| < |projectorSize D₀| + 1
      linarith
    have hT : Tendsto projectorSize (𝓝 (D t)) (𝓝 (projectorSize (D t))) :=
      projectorSize_contDiff.continuous.continuousAt.tendsto
    exact hT.eventually (b.eventuallyEq_one_of_mem_ball hInside)
  have hActual (t : ℝ) : cut t (D t) = f t (D t) := by
    have hb : b (projectorSize (D t)) = 1 := (hNear t).self_of_nhds
    simp only [cut, B, hb, one_smul, f]
  refine ⟨D, hStart, ?_, ?_⟩
  · intro t
    refine ⟨?_, hHermAll t, hIdemAll t, hTraceAll t, ?_⟩
    · change HasDerivAt D (f t (D t)) t
      rw [← hActual t]
      exact hD t
    · change frob (D t) = frob D₀
      apply (sq_eq_sq₀ (frob_nonneg _) (frob_nonneg _)).mp
      rw [← projectorSize_eq, ← projectorSize_eq, hSizeAll]
  · intro D' hD'₀ hD'
    let S : Set ℝ := {t | D' t = D t}
    have hD'Cont : Continuous D' :=
      continuous_iff_continuousAt.mpr fun t => (hD' t).continuousAt
    have hClosed : IsClosed S := isClosed_eq hD'Cont hDCont
    have hOpen : IsOpen S := by
      refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
      have hEq : D' t = D t := ht
      have hTD : Tendsto D' (𝓝 t) (𝓝 (D t)) := hEq ▸ hD'Cont.continuousAt.tendsto
      have hLocal : ∀ᶠ s in 𝓝 t, HasDerivAt D' (cut s (D' s)) s := by
        filter_upwards [hTD.eventually (hNear t)] with s hs
        have hVal : cut s (D' s) = f s (D' s) := by
          simp only [cut, B, hs, one_smul, f]
        rw [hVal]
        exact hD' s
      exact ode_germ_of_window_lipschitz cut hLip hEq hLocal (Eventually.of_forall hD)
    have hAll : S = univ :=
      IsClopen.eq_univ ⟨hClosed, hOpen⟩ ⟨0, hD'₀.trans hStart.symm⟩
    funext t
    exact (show t ∈ S by rw [hAll]; trivial)

end Coelestis.Response
