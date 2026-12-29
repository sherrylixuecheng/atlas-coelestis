import Coelestis.GeneralRelativity.HawkingPenroseLorentzianWindow
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullIndex

/-!
# GR-14 · The intrinsic index form in a parallel screen frame

Lift a vector of scalar coefficients by summing the corresponding parallel screen
vectors. The Gram matrix is minus the identity in the vendor's metric signature.
The matrix of tidal coefficients is the negative of the actual curvature pairing,
with the first matrix index in the second slot of that pairing. The covariant
Leibniz rule and parallelism identify the derivative of the lifted field almost
everywhere. These facts give the sign reversal of the entire index form, including
off-diagonal tidal terms.

The intrinsic identity holds for Atlas's admissible variations. The proper-time
comparison obtains the vendor's closed-piece `C¹` regularity of the lift from
the same regularity of the scalar coefficients. Atlas's admissibility controls
derivatives outside finitely many breaks and need not supply their one-sided limits. On a nondegenerate null geodesic segment,
parallel transport constructs the required negative-orthonormal screen. The
trace of the resulting tidal matrix is the actual null Ricci curvature.

This uses the Apache-2.0 or4nge19/pseudo-riemannian pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Filter Set MeasureTheory PseudoRiemannian PseudoInnerProductSpace CovariantDerivative Matrix
open scoped Manifold Topology ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]
  {γ : ℝ → M} {a b : ℝ} {d : ℕ}

local notation "segment" => Icc a b
local notation "tangent[" t "]" => TotalSpace.snd (velocityWithin I γ segment t)

/-- Lift scalar screen components to a transverse tangent field. -/
noncomputable def hawkingPenroseScreenLift (Y : Fin d → ∀ t, TangentSpace I (γ t))
    (η : ℝ → Fin d → ℝ) : ∀ t, TangentSpace I (γ t) :=
  ∑ i, fun t ↦ η t i • Y i t

/-- The tidal map in a negative-orthonormal screen, with the range index first. -/
noncomputable def hawkingPenroseScreenTidal
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov 1]
    (γ : ℝ → M) (a b : ℝ) (Y : Fin d → ∀ t, TangentSpace I (γ t))
    (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ -pseudoInner ℝ (cov.tidalMap (γ t) (velocityWithin I γ (Icc a b) t).2 (Y j t)) (Y i t)

private lemma screen_inner_sum_left {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] {ι : Type*} [Fintype ι]
    (x : ι → V) (y : V) :
    pseudoInner ℝ (∑ i, x i) y = ∑ i, pseudoInner ℝ (x i) y := by
  rw [← pseudoInnerSL_apply (𝕜 := ℝ), map_sum]
  simp only [ContinuousLinearMap.sum_apply, pseudoInnerSL_apply]

private lemma screen_inner_sum_right {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] {ι : Type*} [Fintype ι]
    (x : V) (y : ι → V) :
    pseudoInner ℝ x (∑ i, y i) = ∑ i, pseudoInner ℝ x (y i) :=
  map_sum (pseudoInnerSL (𝕜 := ℝ) x) y Finset.univ

/-- In a parallel negative-orthonormal frame, the intrinsic index on a lifted
variation is the negative of Atlas's screen index. -/
theorem hawking_penrose_indexForm_eq_neg_screen (hab : a < b)
    (hg : cov.IsGeodesicOn γ segment)
    (Y : Fin d → ∀ t, TangentSpace I (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ segment (Y i))
    (hGram : ∀ t ∈ segment, ∀ i j,
      pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0)
    {η η' : ℝ → Fin d → ℝ} (hAdmissible : VecAdmissibleVariation a b η η') :
    cov.indexForm γ a b (hawkingPenroseScreenLift Y η) (hawkingPenroseScreenLift Y η) =
      -vecIndexForm (hawkingPenroseScreenTidal cov γ a b Y) a b η η' := by
  classical
  let breaks (i : Fin d) : Finset ℝ := (hAdmissible i).2.2.2.1.choose
  have hBreaks : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i, t ∉ breaks i := ae_all_iff.2 fun i ↦ by
    rw [ae_iff]
    simpa using (breaks i).measure_zero (volume : Measure ℝ)
  unfold indexForm vecIndexForm
  rw [uIcc_of_le hab.le, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hBreaks, (volume : Measure ℝ).ae_ne b] with t hBreak hne ht
  rw [uIoc_of_le hab.le] at ht
  have hInterior : t ∈ Ioo a b := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  have hMem : t ∈ segment := Ioo_subset_Icc_self hInterior
  have hUnique := uniqueDiffOn_Icc hab t hMem
  have hDerivative (i : Fin d) : HasDerivAt (fun u ↦ η u i) (η' t i) t :=
    ((hAdmissible i).2.2.2.1.choose_spec t hInterior (hBreak i)).1
  let field (i : Fin d) (u : ℝ) : TangentSpace I (γ u) := η u i • Y i u
  have hDiff (i : Fin d) : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun u ↦ (⟨γ u, field i u⟩ : TangentBundle I M)) segment t :=
    (mdifferentiableWithinAt_iff_differentiableWithinAt.mpr
      (hDerivative i).differentiableAt.differentiableWithinAt).smul_section_along
      ((hParallel i).1 t hMem)
  have hLiftDerivative :
      cov.covDerivWithin γ segment (hawkingPenroseScreenLift Y η) t =
        ∑ i, η' t i • Y i t := by
    change cov.covDerivWithin γ segment (∑ i, field i) t = _
    have hSum := cov.pullbackWithin_sum (σ := field) Finset.univ
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hUnique) (fun i _ ↦ hDiff i)
    have hSumApplied : cov.covDerivWithin γ segment (∑ i, field i) t =
        ∑ i, cov.covDerivWithin γ segment (field i) t := by
      simp only [covDerivWithin, hSum, ContinuousLinearMap.sum_apply]
    rw [hSumApplied]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [field, cov.covDerivWithin_smul hUnique ((hParallel i).1 t hMem)
      (hDerivative i).differentiableAt.differentiableWithinAt,
      (hParallel i).2 t hMem, smul_zero, zero_add,
      (hDerivative i).hasDerivWithinAt.derivWithin hUnique]
  have hKinetic :
      pseudoInner ℝ (∑ i, η' t i • Y i t) (∑ i, η' t i • Y i t) =
        -(η' t ⬝ᵥ η' t) := by
    simp_rw [screen_inner_sum_left, real_pseudoInner_smul_left, screen_inner_sum_right,
      pseudoInner_smul_right, hGram t hMem, mul_ite, mul_neg_one, mul_zero]
    simp [dotProduct, mul_neg, Finset.sum_neg_distrib]
  have hTidal :
      pseudoInner ℝ (cov.tidalMap (γ t) (tangent[t]) (hawkingPenroseScreenLift Y η t))
        (hawkingPenroseScreenLift Y η t) =
        -((hawkingPenroseScreenTidal cov γ a b Y t *ᵥ η t) ⬝ᵥ η t) := by
    let B (i j : Fin d) := pseudoInner ℝ (cov.tidalMap (γ t) (tangent[t]) (Y j t)) (Y i t)
    have hL : pseudoInner ℝ (cov.tidalMap (γ t) (tangent[t]) (hawkingPenroseScreenLift Y η t))
        (hawkingPenroseScreenLift Y η t) = ∑ i, ∑ j, η t j * B i j * η t i := by
      simp only [hawkingPenroseScreenLift, Finset.sum_apply, screen_inner_sum_right,
        pseudoInner_smul_right, map_sum, map_smul, screen_inner_sum_left,
        real_pseudoInner_smul_left, Finset.mul_sum, smul_eq_mul, B]
      exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
    rw [hL]
    change (∑ i, ∑ j, η t j * B i j * η t i) =
      -((Matrix.of (fun i j ↦ -B i j) *ᵥ η t) ⬝ᵥ η t)
    simp only [dotProduct, Matrix.mulVec_apply, Matrix.of_apply, Finset.sum_mul,
      ← Finset.sum_neg_distrib, neg_mul, neg_neg]
    refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
    simp only [Matrix.row, Matrix.of_apply]
    ring
  simp only [indexFormIntegrand, hLiftDerivative, hKinetic, hTidal]
  ring

/-- Parallel transport of an initial screen basis gives a negative-orthonormal
screen along a null geodesic, everywhere orthogonal to the geodesic velocity. -/
theorem hawking_penrose_exists_parallel_null_screen
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    [IsLorentzian I M] (hab : a < b) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hg : cov.IsGeodesicOn γ segment) (hNull : IsNull (tangent[a])) :
    ∃ Y : Fin (Module.finrank ℝ E - 2) → ∀ t, TangentSpace I (γ t),
      (∀ i, cov.IsParallelOn γ segment (Y i)) ∧
      ∀ t ∈ segment,
        (∀ i j, pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0) ∧
        (∀ i, pseudoInner ℝ (tangent[t]) (Y i t) = 0) := by
  letI : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have hInitial : a ∈ segment := left_mem_Icc.mpr hab.le
  obtain ⟨e, hOrthogonal, hGram⟩ := PseudoRiemannian.exists_screen_basis (x := γ a) hNull
  obtain ⟨Y, hParallel, hStart⟩ :=
    cov.exists_isParallelOn_family ordConnected_Icc (hg.contMDiffOn_one (uniqueDiffOn_Icc hab))
      hInitial e
  have hm := hcov.isPseudoMetricCompatible
  refine ⟨Y, hParallel, fun t ht ↦ ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · exact (hm.inner_eq_of_isParallelOn ordConnected_Icc (hParallel i) (hParallel j)
      hInitial ht).trans (by rw [hStart i, hStart j]; exact hGram i j)
  · exact (hm.inner_eq_of_isParallelOn ordConnected_Icc hg.isParallelOn_velocityWithin
      (hParallel i) hInitial ht).trans (by rw [hStart i]; exact hOrthogonal i)

/-- The trace of the actual null tidal matrix is the null Ricci contraction,
provided the frame has the screen dimension. -/
theorem hawking_penrose_trace_screenTidal_eq_ricci
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    (hm : cov.IsPseudoMetricCompatible)
    (Y : Fin d → ∀ t, TangentSpace I (γ t)) (t : ℝ)
    (hNull : pseudoInner ℝ (tangent[t]) (tangent[t]) = 0)
    (hDimension : Module.finrank ℝ E = d + 2)
    (hGram : ∀ i j, pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0)
    (hScreen : ∀ i, pseudoInner ℝ (tangent[t]) (Y i t) = 0) :
    trace (hawkingPenroseScreenTidal cov γ a b Y t) =
      cov.ricci (γ t) (tangent[t]) (tangent[t]) := by
  have h := ricci_eq_neg_sum_screen hm (x := γ t) hNull
    (by simpa only [Fintype.card_fin] using hDimension) hGram hScreen
  exact (by rw [Matrix.trace, ← Finset.sum_neg_distrib]; rfl :
      trace (hawkingPenroseScreenTidal cov γ a b Y t) =
        -∑ i, pseudoInner ℝ (cov.tidalMap (γ t) (tangent[t]) (Y i t)) (Y i t)).trans h.symm

private lemma screen_lift_contMDiffOn {s : Set ℝ} {n : ℕ∞ω}
    [ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I]
    (Y : Fin d → ∀ t, TangentSpace I (γ t)) (η : ℝ → Fin d → ℝ)
    (hCurve : ContMDiffOn 𝓘(ℝ) I n γ s)
    (hCoefficients : ∀ i, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) n (fun t ↦ η t i) s)
    (hBasis : ∀ i, ContMDiffOn 𝓘(ℝ) I.tangent n
      (fun t ↦ (⟨γ t, Y i t⟩ : TangentBundle I M)) s) :
    ContMDiffOn 𝓘(ℝ) I.tangent n
      (fun t ↦ (⟨γ t, hawkingPenroseScreenLift Y η t⟩ : TangentBundle I M)) s := by
  classical
  have hSum (indices : Finset (Fin d)) : ContMDiffOn 𝓘(ℝ) I.tangent n
      (fun t ↦ (⟨γ t, ∑ i ∈ indices, η t i • Y i t⟩ : TangentBundle I M)) s := by
    induction indices using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        change ContMDiffOn 𝓘(ℝ) (I.prod 𝓘(ℝ, E)) n (zeroSection E (TangentSpace I) ∘ γ) s
        exact (contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).comp_contMDiffOn hCurve
    | insert i indices hi ih =>
        intro t ht
        simpa only [Finset.sum_insert hi] using
          ((hCoefficients i t ht).smul_section_along (hBasis i t ht)).add_section_along (ih t ht)
  simpa only [hawkingPenroseScreenLift, Finset.sum_apply] using hSum Finset.univ

/-- A negative screen index precludes proper-time maximality on an actual
manifold segment when the scalar components are `C¹` on the closed pieces. -/
theorem hawking_penrose_length_lt_timeSeparation_of_parallel_screen
    [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
    [IsLorentzian I M] {o : TimeOrientation I M} {b : ℝ}
    (hb : 0 < b) (hcov : cov.IsPseudoLeviCivitaConnection)
    (hint : ∀ t ∈ Icc 0 b, I.IsInteriorPoint (γ t))
    (hg : cov.IsGeodesicOn γ (Icc 0 b))
    (hFuture : (velocityWithin I γ (Icc 0 b) 0).2 ∈ o.coneStructure.cone (γ 0))
    (Y : Fin d → ∀ t, TangentSpace I (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ (Icc 0 b) (Y i))
    (hGram : ∀ i j, pseudoInner ℝ (Y i 0) (Y j 0) = if i = j then -1 else 0)
    (hScreen : ∀ i, pseudoInner ℝ (Y i 0) (velocityWithin I γ (Icc 0 b) 0).2 = 0)
    {η η' : ℝ → Fin d → ℝ} (hAdmissible : VecAdmissibleVariation 0 b η η')
    (hRegular : ∀ i, IsPiecewiseContMDiffOn 𝓘(ℝ) 1 (fun t ↦ η t i) 0 b)
    (hNegative : vecIndexForm (hawkingPenroseScreenTidal cov γ 0 b Y) 0 b η η' < 0) :
    ENNReal.ofReal (lorentzianLength I γ 0 b) < o.timeSeparation (γ 0) (γ b) := by
  classical
  letI : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have hCurve := hg.contMDiffOn_one (uniqueDiffOn_Icc hb)
  letI : IsManifold I (((0 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 2) (by norm_num)
  letI : ContMDiffVectorBundle (((0 : ℕ∞) : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) I :=
    ContMDiffVectorBundle.of_le (n := 2) (by norm_num)
  have hBasis (i : Fin d) : ContMDiffOn 𝓘(ℝ) I.tangent 1
      (fun t ↦ (⟨γ t, Y i t⟩ : TangentBundle I M)) (Icc 0 b) := by
    simpa using (hParallel i).contMDiffOn (r := 0) ordConnected_Icc (by simpa using hCurve)
  choose breaks hPieces using fun i ↦ (hRegular i).2
  have hLiftRegular : IsPiecewiseContMDiffOn I.tangent 1
      (fun t ↦ (⟨γ t, hawkingPenroseScreenLift Y η t⟩ : TangentBundle I M)) 0 b := by
    refine ⟨?_, Finset.univ.biUnion breaks, fun c e hc he hNoBreak ↦ ?_⟩
    · exact (screen_lift_contMDiffOn Y η (n := 0) (hCurve.of_le zero_le_one)
        (fun i ↦ contMDiffOn_zero_iff.mpr (hRegular i).continuousOn)
        (fun i ↦ (hBasis i).of_le zero_le_one)).continuousOn
    · have hSub : Icc c e ⊆ Icc 0 b := Icc_subset_Icc hc he
      exact screen_lift_contMDiffOn Y η (hCurve.mono hSub)
        (fun i ↦ hPieces i c e hc he fun t ht ↦
          hNoBreak t (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ht⟩))
        (fun i ↦ (hBasis i).mono hSub)
  have hInitial : (0 : ℝ) ∈ Icc 0 b := left_mem_Icc.mpr hb.le
  have hm := hcov.isPseudoMetricCompatible
  have hGramAt (t : ℝ) (ht : t ∈ Icc 0 b) (i j : Fin d) :
      pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0 :=
    (hm.inner_eq_of_isParallelOn ordConnected_Icc (hParallel i) (hParallel j)
      hInitial ht).trans (hGram i j)
  have hScreenAt (t : ℝ) (ht : t ∈ Icc 0 b) (i : Fin d) :
      pseudoInner ℝ (Y i t) (velocityWithin I γ (Icc 0 b) t).2 = 0 :=
    (hm.inner_eq_of_isParallelOn ordConnected_Icc (hParallel i) hg.isParallelOn_velocityWithin
      hInitial ht).trans (hScreen i)
  have hStart : hawkingPenroseScreenLift Y η 0 = 0 := by
    simp [hawkingPenroseScreenLift, Finset.sum_apply, fun i ↦ (hAdmissible i).2.1]
  have hEnd : hawkingPenroseScreenLift Y η b = 0 := by
    simp [hawkingPenroseScreenLift, Finset.sum_apply, fun i ↦ (hAdmissible i).2.2.1]
  refine hawking_penrose_length_lt_timeSeparation_of_fixed_index hcov hint hg hFuture
    (hawkingPenroseScreenLift Y η) hLiftRegular hStart hEnd (fun t ht ↦ ?_) ?_
  · change pseudoInner ℝ (E := TangentSpace I (γ t)) (hawkingPenroseScreenLift Y η t)
      (velocityWithin I γ (Icc 0 b) t).2 = 0
    unfold hawkingPenroseScreenLift
    simp only [Finset.sum_apply]
    have hSum := screen_inner_sum_left (fun i : Fin d ↦ η t i • Y i t)
      (show TangentSpace I (γ t) from (velocityWithin I γ (Icc 0 b) t).2)
    exact hSum.trans (Finset.sum_eq_zero (fun i _ ↦
      (real_pseudoInner_smul_left (η t i) (Y i t) _).trans (by rw [hScreenAt t ht i, mul_zero])))
  · rw [hawking_penrose_indexForm_eq_neg_screen hb hg Y hParallel hGramAt hAdmissible]
    exact neg_pos.mpr hNegative

end Coelestis.GeneralRelativity
