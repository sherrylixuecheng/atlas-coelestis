import Coelestis.GeneralRelativity.HawkingPenroseVertexJacobiIndexAssembly
import Coelestis.GeneralRelativity.HawkingPenroseVertexJacobiSprayAssembly
import Coelestis.GeneralRelativity.HawkingPenroseIntrinsicScreen

/-!
# GR-14 · Vertex Jacobi fields and a fixed-endpoint null shortcut

In a parallel screen frame the Jacobi equation gives a Green identity.
Normalize the vertex columns at an interior parameter and taper them
linearly to the terminal event. The sum of the indices is bounded above
by the endpoint derivative trace plus the taper energy. A negative
trace and nonnegative Ricci convergence therefore give an actual
chronological shortcut from the vertex.

The first-order variational equation of the actual geodesic spray gives
the intrinsic Jacobi equation, and parallel screen projection identifies
its vertex columns with the differential of the point exponential.
A nontrivial screen kernel gives a shortcut beyond a focal parameter.
At an invertible screen value, the slope trace normalized by its inverse
gives a second shortcut criterion under null Ricci convergence. The
variation uses a fixed vertex and needs no smooth optical cut.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set MeasureTheory Filter Matrix Bundle Manifold
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Interval Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {d : ℕ}

section Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

private theorem screen_tidal_coordinates
    (hm : cov.IsPseudoMetricCompatible) {x : M} {k X : TangentSpace I x}
    (F : Fin d → TangentSpace I x)
    (hDimension : d = Module.finrank ℝ (NullScreen k))
    (hGram : ∀ i j, pseudoInner ℝ (F i) (F j) = if i = j then -1 else 0)
    (hOrth : ∀ i, pseudoInner ℝ k (F i) = 0) (hX : pseudoInner ℝ k X = 0) (i : Fin d) :
    -pseudoInner ℝ (cov.tidalMap x k X) (F i) =
      (Matrix.of (fun i j ↦ -pseudoInner ℝ (cov.tidalMap x k (F j)) (F i)) *ᵥ
        (fun j ↦ -pseudoInner ℝ X (F j))) i := by
  classical
  let B (j : Fin d) : NullScreen k :=
    (screenLine k).mkQ ⟨F j, mem_orthogonal_span_singleton.2 (hOrth j)⟩
  let Q : NullScreen k := (screenLine k).mkQ ⟨X, mem_orthogonal_span_singleton.2 hX⟩
  have hQGram (i j : Fin d) : screenMetric k (B i) (B j) = if i = j then -1 else 0 :=
    hGram i j
  have hInd : LinearIndependent ℝ B :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := screenMetric k)
      (fun i j hij ↦ (hQGram i j).trans (if_neg hij))
      (fun i ↦ by rw [hQGram, if_pos rfl]; norm_num)
  let e := basisOfLinearIndependentOfCardEqFinrank' B hInd
    (by simpa only [Fintype.card_fin] using hDimension)
  have he (i : Fin d) : e i = B i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' B hInd _) i
  have hCoeff (i : Fin d) : e.repr Q i = -pseudoInner ℝ X (F i) := by
    let L := (screenMetric k).flip (B i)
    have hVal : L Q = pseudoInner ℝ X (F i) := rfl
    have hSum : L Q = -(e.repr Q i) := by
      conv_lhs => rw [← e.sum_repr Q, map_sum]
      simp only [map_smul, he, L, smul_eq_mul]
      change (∑ j, e.repr Q j * (screenMetric k) (B j) (B i)) = _
      simp only [hQGram]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hi
        exact (hi (Finset.mem_univ _)).elim
    linarith
  let A := screenCurvature hm x k
  let L := (screenMetric k).flip (B i)
  have hA (j : Fin d) :
      L (A (e j)) = pseudoInner ℝ (cov.tidalMap x k (F j)) (F i) := by
    rw [he]
    rfl
  have hQPair : L (A Q) = pseudoInner ℝ (cov.tidalMap x k X) (F i) := rfl
  rw [← hQPair, ← e.sum_repr Q, map_sum, map_sum, Matrix.mulVec_apply, dotProduct]
  simp only [map_smul, hA, hCoeff, smul_eq_mul, Matrix.of_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.row, Matrix.of_apply]
    ring

/-- Project the intrinsic Jacobi equation to a parallel screen frame. The
    component `yᵢ=-g(J,Fᵢ)` satisfies the screen Jacobi equation with the
    same tidal matrix used by the fixed-endpoint index form. -/
theorem hawking_penrose_screen_jacobi_of_intrinsic_jacobi
    {γ : ℝ → M} {a b : ℝ} (hab : a < b) (hm : cov.IsPseudoMetricCompatible)
    (F : Fin d → ∀ t, TangentSpace I (γ t)) (hParallel : ∀ i, cov.IsParallelOn γ (Icc a b) (F i))
    (J : ∀ t, TangentSpace I (γ t))
    (hJ : ∀ t ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun s ↦ (⟨γ s, J s⟩ : TangentBundle I M)) (Icc a b) t)
    (hD : ∀ t ∈ Icc a b, MDifferentiableWithinAt 𝓘(ℝ) I.tangent
      (fun s ↦ (⟨γ s, cov.covDerivWithin γ (Icc a b) J s⟩ : TangentBundle I M)) (Icc a b) t)
    (hEquation : ∀ t ∈ Icc a b,
      cov.covDerivWithin γ (Icc a b) (cov.covDerivWithin γ (Icc a b) J) t =
        -cov.tidalMap (γ t) (velocityWithin I γ (Icc a b) t).2 (J t))
    (hDimension : ∀ t ∈ Icc a b,
      d = Module.finrank ℝ (NullScreen (velocityWithin I γ (Icc a b) t).2))
    (hGram : ∀ t ∈ Icc a b, ∀ i j,
      pseudoInner ℝ (F i t) (F j t) = if i = j then -1 else 0)
    (hOrth : ∀ t ∈ Icc a b, ∀ i, pseudoInner ℝ (velocityWithin I γ (Icc a b) t).2 (F i t) = 0)
    (hTransverse : ∀ t ∈ Icc a b, pseudoInner ℝ (velocityWithin I γ (Icc a b) t).2 (J t) = 0) :
    PointScreenJacobiEquation (hawkingPenroseScreenTidal cov γ a b F) a b
      (fun t i ↦ -pseudoInner ℝ (J t) (F i t))
      (fun t i ↦ -pseudoInner ℝ (cov.covDerivWithin γ (Icc a b) J t) (F i t)) := by
  intro t ht i
  have hDt := uniqueDiffOn_Icc hab t ht
  have hF := (hParallel i).1 t ht
  have hPair (G : ∀ t, TangentSpace I (γ t))
      (hG : MDifferentiableWithinAt 𝓘(ℝ) I.tangent
        (fun s ↦ (⟨γ s, G s⟩ : TangentBundle I M)) (Icc a b) t) :
      HasDerivWithinAt (fun s ↦ -pseudoInner ℝ (G s) (F i s))
        (-pseudoInner ℝ (cov.covDerivWithin γ (Icc a b) G t) (F i t)) (Icc a b) t := by
    have hDiff := mdifferentiableWithinAt_iff_differentiableWithinAt.1 (hG.pseudoInner_bundle hF)
    have hDA := hDiff.hasDerivWithinAt.neg
    rwa [hm.derivWithin_inner_covDerivWithin hDt hG hF, (hParallel i).2 t ht,
      pseudoInner_zero_right, add_zero] at hDA
  refine ⟨hPair J (hJ t ht), ?_⟩
  have hDA := hPair (cov.covDerivWithin γ (Icc a b) J) (hD t ht)
  rw [hEquation t ht, pseudoInner_neg_left, neg_neg] at hDA
  have hTidal := screen_tidal_coordinates hm (fun j ↦ F j t) (hDimension t ht)
    (hGram t ht) (hOrth t ht) (hTransverse t ht) i
  change -pseudoInner ℝ (cov.tidalMap (γ t) (velocityWithin I γ (Icc a b) t).2 (J t)) (F i t) =
    (hawkingPenroseScreenTidal cov γ a b F t *ᵥ (fun j ↦ -pseudoInner ℝ (J t) (F j t))) i at hTidal
  rwa [← hTidal, neg_neg]

variable (γ : ℝ → M) (F : Fin d → ∀ t, TangentSpace I (γ t))

local notation "tidal" => (fun t : ℝ ↦ Matrix.of (fun i j ↦
  -pseudoInner ℝ (cov.tidalMap (γ t) (TotalSpace.snd (velocity I γ t)) (F j t)) (F i t)))

set_option maxHeartbeats 800000 in
/-- Negative trace for normalized vertex screen Jacobi fields forces a
    chronological shortcut from the original vertex. No smooth endpoint
    cut or moving source is used. -/
theorem hawking_penrose_null_exit_of_vertex_screen_jacobi_trace
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hγ : cov.IsGeodesicOn γ univ) (hInterior : ∀ t, I.IsInteriorPoint (γ t))
    (hFuture : (velocity I γ 0).2 ∈ o.coneStructure.cone (γ 0))
    (hParallel : ∀ i, cov.IsParallelOn γ univ (F i))
    (hGram : ∀ i j, pseudoInner ℝ (F i 0) (F j 0) = if i = j then -1 else 0)
    (hOrthogonal : ∀ i, pseudoInner ℝ (F i 0) (velocity I γ 0).2 = 0)
    {a : ℝ} (ha : 0 < a)
    {Y U : Fin d → ℝ → Fin d → ℝ}
    (hJacobi : ∀ i, PointScreenJacobiEquation tidal 0 a (Y i) (U i))
    (hVertex : ∀ i, Y i 0 = 0)
    (hNormalized : ∀ i, Y i a = Pi.single i 1)
    (hRicci : ∀ t, a ≤ t → 0 ≤ trace (tidal t))
    (hNegative : (∑ i, U i a i) < 0) :
    ∃ b > a, o.coneStructure.ChronoLT (γ 0) (γ b) := by
  have hVelocityParallel : cov.IsParallelOn γ univ (fun t ↦ (velocity I γ t).2) := by
    refine hγ.isParallelOn_velocityWithin.congr fun t _ ↦ ?_
    exact TotalSpace.mk_inj.mp (congrFun (velocityWithin_univ γ) t).symm
  have hContinuous : Continuous tidal := continuous_matrix fun i j ↦ by
    change Continuous (-(fun t : ℝ ↦ pseudoInner ℝ
      (cov.curvatureTensor (γ t) (F j t) (velocity I γ t).2 (velocity I γ t).2) (F i t)))
    exact (continuousOn_univ.mp (cov.continuousOn_inner_curvatureTensor (hParallel j).1.continuousOn
      hVelocityParallel.1.continuousOn hVelocityParallel.1.continuousOn
      (hParallel i).1.continuousOn)).neg
  obtain ⟨b, hab, η, η', hAdmissible, hRegular, hIndex⟩ :=
    hawking_penrose_exists_negative_screen_index_of_jacobi_trace
      ha hContinuous hJacobi hVertex hNormalized hRicci hNegative
  have hb : 0 < b := ha.trans hab
  have hGeo := hγ.mono (subset_univ (Icc 0 b)) (uniqueDiffOn_Icc hb)
  have hVelocity (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) :
      velocityWithin I γ (Icc 0 b) t = velocity I γ t := by
    rw [velocityWithin_subset (subset_univ (Icc (0 : ℝ) b)) (uniqueDiffOn_Icc hb t ht)
      (hγ.mdifferentiableWithinAt (mem_univ t)), velocityWithin_univ]
  have hAtZero := hVelocity 0 (left_mem_Icc.2 hb.le)
  have hCompare : vecIndexForm (hawkingPenroseScreenTidal cov γ 0 b F) 0 b η η' < 0 := by
    have he : vecIndexForm (hawkingPenroseScreenTidal cov γ 0 b F) 0 b η η' =
        vecIndexForm tidal 0 b η η' := by
      unfold vecIndexForm
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hb.le]
      intro t ht
      have hK : hawkingPenroseScreenTidal cov γ 0 b F t = tidal t := by
        ext i j
        change -pseudoInner ℝ (cov.tidalMap (γ t) (velocityWithin I γ (Icc 0 b) t).2 (F j t)) (F i t) =
          -pseudoInner ℝ (cov.tidalMap (γ t) (velocity I γ t).2 (F j t)) (F i t)
        rw [hVelocity t ht]
      change η' t ⬝ᵥ η' t - (hawkingPenroseScreenTidal cov γ 0 b F t *ᵥ η t) ⬝ᵥ η t =
        η' t ⬝ᵥ η' t - (tidal t *ᵥ η t) ⬝ᵥ η t
      rw [hK]
    exact he ▸ hIndex
  have hFut : (velocityWithin I γ (Icc 0 b) 0).2 ∈ o.coneStructure.cone (γ 0) := by
    rw [hAtZero]
    exact hFuture
  have hFOrth : ∀ i, pseudoInner ℝ (F i 0) (velocityWithin I γ (Icc 0 b) 0).2 = 0 := by
    intro i
    rw [hAtZero]
    exact hOrthogonal i
  have hStrict := hawking_penrose_length_lt_timeSeparation_of_parallel_screen
    (γ := γ) (o := o) (η := η) (η' := η') hb hcov (fun t _ ↦ hInterior t) hGeo hFut F
    (fun i ↦ (hParallel i).mono (subset_univ _)) hGram hFOrth hAdmissible hRegular hCompare
  exact ⟨b, hab, (o.timeSeparation_pos_iff o.isCausallyPlain_coneStructure).1
    (bot_le.trans_lt hStrict)⟩

end Lorentzian

section SprayInChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- A column of the vertex Jacobi matrix comes from the differential of the
    point exponential applied to an initial screen vector. Its initial slope
    is the corresponding coordinate vector of the parallel screen frame. -/
theorem hawking_penrose_vertex_screen_jacobi_column
    [IsLorentzian I M] (hcov : cov.IsPseudoLeviCivitaConnection)
    {p : M} (k w : TangentSpace I p) {b : ℝ} (hb : 0 < b)
    (hDomain : b ∈ cov.geodesicDomain ⟨p, k⟩) {γ : ℝ → M}
    (hCurve : (fun t ↦ (maximalIntegralCurve cov.geodesicSpray
      (⟨p, k + (0 : ℝ) • w⟩ : TangentBundle I M) t).proj) = γ)
    (F : Fin d → ∀ t, TangentSpace I (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ (Icc 0 b) (F i))
    (hDimension : ∀ t ∈ Icc (0 : ℝ) b,
      d = Module.finrank ℝ (NullScreen (velocityWithin I γ (Icc 0 b) t).2))
    (hGram : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      pseudoInner ℝ (F i t) (F j t) = if i = j then -1 else 0)
    (hOrth : ∀ t ∈ Icc (0 : ℝ) b, ∀ i,
      pseudoInner ℝ (velocityWithin I γ (Icc 0 b) t).2 (F i t) = 0)
    (i : Fin d) (hInitial : (⟨γ 0, F i 0⟩ : TangentBundle I M) = ⟨p, w⟩) :
    ∃ J : ∀ t, TangentSpace I (γ t),
      let y (t : ℝ) (j : Fin d) := -pseudoInner ℝ (J t) (F j t)
      let v (t : ℝ) (j : Fin d) := -pseudoInner ℝ (cov.covDerivWithin γ (Icc 0 b) J t) (F j t)
      PointScreenJacobiEquation (hawkingPenroseScreenTidal cov γ 0 b F) 0 b y v ∧
      y 0 = 0 ∧ v 0 = Pi.single i 1 ∧
      ∀ t ∈ Icc (0 : ℝ) b, (⟨γ t, J t⟩ : TangentBundle I M) =
        ⟨cov.expAt p (t • k), mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (t • k) (t • w)⟩ := by
  subst γ
  let Φ (r t : ℝ) := maximalIntegralCurve cov.geodesicSpray
    (⟨p, k + r • w⟩ : TangentBundle I M) t
  let γ (t : ℝ) := (Φ 0 t).proj
  let J (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
  have hZero : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  obtain ⟨hFam, -, hExp⟩ := hawking_penrose_vertex_spray_variation k w hb.le hDomain
  have hVelocity : velocityWithin I γ (Icc 0 b) 0 = (⟨p, k⟩ : TangentBundle I M) := by
    rw [(hFam.self_of_nhds).velocityWithin_proj_eq hZero (uniqueDiffOn_Icc hb 0 hZero)]
    simp only [Φ, maximalIntegralCurve_zero, zero_smul, add_zero]
  have hAngular := (pseudoInner_eq_of_tangentBundle_eq hVelocity hInitial).symm.trans
    (hOrth 0 hZero i)
  obtain ⟨hInit, hSlope, hAll⟩ := hawking_penrose_vertex_intrinsic_jacobi hcov k w hAngular hb hDomain
  have hJZero : J 0 = 0 := by
    refine TotalSpace.mk_inj.mp (hInit.trans ?_)
    exact congrArg (fun x : M ↦ (⟨x, 0⟩ : TangentBundle I M))
      (congrArg TotalSpace.proj hInitial).symm
  have hDZero : cov.covDerivWithin γ (Icc 0 b) J 0 = F i 0 :=
    TotalSpace.mk_inj.mp (hSlope.trans hInitial.symm)
  refine ⟨J, hawking_penrose_screen_jacobi_of_intrinsic_jacobi hb
    hcov.isPseudoMetricCompatible F hParallel J (fun t ht ↦ (hAll t ht).1)
    (fun t ht ↦ (hAll t ht).2.1) (fun t ht ↦ (hAll t ht).2.2.1)
    hDimension hGram hOrth (fun t ht ↦ (hAll t ht).2.2.2), ?_, ?_, hExp⟩
  · funext j
    change -pseudoInner ℝ (J 0) (F j 0) = 0
    rw [hJZero, pseudoInner_zero_left, neg_zero]
  · funext j
    change -pseudoInner ℝ (cov.covDerivWithin γ (Icc 0 b) J 0) (F j 0) = (Pi.single i (1 : ℝ) : Fin d → ℝ) j
    rw [hDZero, hGram 0 hZero]
    by_cases hj : j = i
    · subst j
      simp
    · simp [Pi.single_eq_of_ne hj, Ne.symm hj]

/-- A nonzero angular mode whose point-exponential differential has zero
    screen class at an interior parameter gives an actual chronological
    shortcut to every later event inside the chosen affine window. -/
theorem hawking_penrose_null_exit_of_vertex_exponential_screen_hit
    [IsLorentzian I M] {o : TimeOrientation I M}
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {p : M} (k w : TangentSpace I p) (hAngular : pseudoInner ℝ k w = 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hDomain : b ∈ cov.geodesicDomain ⟨p, k⟩)
    {γ : ℝ → M}
    (hCurve : (fun t ↦ (maximalIntegralCurve cov.geodesicSpray
      (⟨p, k + (0 : ℝ) • w⟩ : TangentBundle I M) t).proj) = γ)
    (hFuture : (velocityWithin I γ (Icc 0 b) 0).2 ∈ o.coneStructure.cone (γ 0))
    (F : Fin d → ∀ t, TangentSpace I (γ t))
    (hParallel : ∀ i, cov.IsParallelOn γ (Icc 0 b) (F i))
    (hDimension : ∀ t ∈ Icc (0 : ℝ) b,
      d = Module.finrank ℝ (NullScreen (velocityWithin I γ (Icc 0 b) t).2))
    (hGram : ∀ t ∈ Icc (0 : ℝ) b, ∀ i j,
      pseudoInner ℝ (F i t) (F j t) = if i = j then -1 else 0)
    (hOrth : ∀ t ∈ Icc (0 : ℝ) b, ∀ i,
      pseudoInner ℝ (velocityWithin I γ (Icc 0 b) t).2 (F i t) = 0)
    (hNonzero : ∃ i, ∃ f : TangentSpace I p,
      (⟨γ 0, F i 0⟩ : TangentBundle I M) = ⟨p, f⟩ ∧ pseudoInner ℝ w f ≠ 0)
    (hHit : ∃ v : TangentSpace I (γ a),
      (⟨γ a, v⟩ : TangentBundle I M) =
        ⟨cov.expAt p (a • k), mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (a • k) (a • w)⟩ ∧
      ∀ i, pseudoInner ℝ v (F i a) = 0) :
    o.coneStructure.ChronoLT (γ 0) (γ b) := by
  subst γ
  let Φ (r t : ℝ) := maximalIntegralCurve cov.geodesicSpray
    (⟨p, k + r • w⟩ : TangentBundle I M) t
  let γ (t : ℝ) := (Φ 0 t).proj
  let J (t : ℝ) := mfderiv 𝓘(ℝ) I (fun r ↦ (Φ r t).proj) 0 (1 : ℝ)
  let y (t : ℝ) (i : Fin d) := -pseudoInner ℝ (J t) (F i t)
  let v (t : ℝ) (i : Fin d) := -pseudoInner ℝ (cov.covDerivWithin γ (Icc 0 b) J t) (F i t)
  let K := hawkingPenroseScreenTidal cov γ 0 b F
  have hb := ha.trans hab
  have hZero : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hA : a ∈ Icc 0 b := ⟨ha.le, hab.le⟩
  have hm := hcov.isPseudoMetricCompatible
  obtain ⟨hFam, -, hExp⟩ := hawking_penrose_vertex_spray_variation k w hb.le hDomain
  have hGeo := (hFam.self_of_nhds).isGeodesicOn_proj (uniqueDiffOn_Icc hb)
  obtain ⟨hInit, hSlope, hAll⟩ := hawking_penrose_vertex_intrinsic_jacobi hcov k w hAngular hb hDomain
  have hEquation : PointScreenJacobiEquation K 0 a y v := by
    have hFull := hawking_penrose_screen_jacobi_of_intrinsic_jacobi hb hm F hParallel J
      (fun t ht ↦ (hAll t ht).1) (fun t ht ↦ (hAll t ht).2.1)
      (fun t ht ↦ (hAll t ht).2.2.1) hDimension hGram hOrth (fun t ht ↦ (hAll t ht).2.2.2)
    have hSub : Icc (0 : ℝ) a ⊆ Icc 0 b := Icc_subset_Icc_right hab.le
    intro t ht i
    exact ⟨(hFull t (hSub ht) i).1.mono hSub, (hFull t (hSub ht) i).2.mono hSub⟩
  have hK : ContinuousOn K (Icc 0 b) := by
    rw [continuousOn_iff_continuous_restrict]
    apply continuous_matrix
    intro i j
    have hT := hGeo.isParallelOn_velocityWithin.1.continuousOn
    exact continuousOn_iff_continuous_restrict.mp (by
      simpa only [K, hawkingPenroseScreenTidal, tidalMap_apply] using
        (cov.continuousOn_inner_curvatureTensor (hParallel j).1.continuousOn hT hT
          (hParallel i).1.continuousOn).neg)
  have hSymm (t : ℝ) : (K t)ᵀ = K t := by
    ext i j
    simp only [K, transpose_apply, hawkingPenroseScreenTidal]
    exact congrArg Neg.neg ((hm.inner_tidalMap_comm hcov.torsion (γ t)
      (show TangentSpace I (γ t) from (velocityWithin I γ (Icc 0 b) t).2)
      (F i t) (F j t)).trans (real_pseudoInner_comm _ _))
  have hStart : y 0 = 0 := by
    have hInit' := hInit.trans (congrArg (fun x : M ↦ (⟨x, 0⟩ : TangentBundle I M))
      (congrArg TotalSpace.proj hInit).symm)
    funext i
    change -pseudoInner ℝ (J 0) (F i 0) = 0
    have hJZero : J 0 = 0 := TotalSpace.mk_inj.mp hInit'
    rw [hJZero, pseudoInner_zero_left, neg_zero]
  have hAngularSlope : v 0 ≠ 0 := by
    obtain ⟨i, f, hFi, hPair⟩ := hNonzero
    intro hv
    have hV : v 0 i = -pseudoInner ℝ w f :=
      congrArg Neg.neg (pseudoInner_eq_of_tangentBundle_eq hSlope hFi)
    exact hPair (neg_eq_zero.mp (hV.symm.trans (congrFun hv i)))
  have hEnd : y a = 0 := by
    obtain ⟨Q, hQ, hOrthQ⟩ := hHit
    have hJ : J a = Q := TotalSpace.mk_inj.mp ((hExp a hA).trans hQ.symm)
    funext i
    change -pseudoInner ℝ (J a) (F i a) = 0
    rw [hJ, hOrthQ, neg_zero]
  have hEndSlope := hawking_penrose_screen_jacobi_slope_ne_zero_at_hit ha.le
    (hK.mono (Icc_subset_Icc_right hab.le)) hEquation hAngularSlope hEnd
  obtain ⟨η, η', hAdmissible, hRegular, hIndex⟩ :=
    hawking_penrose_negative_screen_index_beyond_jacobi_zero
      ha hab hK hSymm hEquation hStart hEnd hEndSlope
  have hStrict := hawking_penrose_length_lt_timeSeparation_of_parallel_screen hb hcov
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint) hGeo hFuture F hParallel (hGram 0 hZero)
    (fun i ↦ (real_pseudoInner_comm _ _).trans (hOrth 0 hZero i)) hAdmissible hRegular hIndex
  exact (o.timeSeparation_pos_iff o.isCausallyPlain_coneStructure).1 (bot_le.trans_lt hStrict)

/-- On a complete null ray define the regular Jacobi expansion by
    `trace(U A⁻¹)`, with `A` the vertex Jacobi matrix and `U` its covariant
    slope matrix. A negative value gives chronological exit under null
    Ricci convergence, using the fixed-vertex variation. -/
theorem hawking_penrose_vertex_exponential_optical_trace
    [IsLorentzian I M] {o : TimeOrientation I M}
    (hcov : cov.IsPseudoLeviCivitaConnection) {p : M} (k : TangentSpace I p)
    {a : ℝ} (ha : 0 < a) (hDomain : a ∈ cov.geodesicDomain ⟨p, k⟩)
    {γ : ℝ → M} (hCurve : cov.maximalGeodesic ⟨p, k⟩ = γ)
    (hGeo : cov.IsGeodesicOn γ univ)
    (hFuture : (velocity I γ 0).2 ∈ o.coneStructure.cone (γ 0))
    (F : Fin d → ∀ t, TangentSpace I (γ t)) (W : Fin d → TangentSpace I p)
    (hInitial : ∀ i, (⟨γ 0, F i 0⟩ : TangentBundle I M) = ⟨p, W i⟩)
    (hParallel : ∀ i, cov.IsParallelOn γ univ (F i))
    (hNull : ∀ t, pseudoInner ℝ (velocity I γ t).2 (velocity I γ t).2 = 0)
    (hDimension : Module.finrank ℝ E = d + 2)
    (hScreenDimension : ∀ t ∈ Icc (0 : ℝ) a,
      d = Module.finrank ℝ (NullScreen (velocity I γ t).2))
    (hGram : ∀ i j, pseudoInner ℝ (F i 0) (F j 0) = if i = j then -1 else 0)
    (hOrth : ∀ i, pseudoInner ℝ (F i 0) (velocity I γ 0).2 = 0)
    (hRicci : ∀ t, a ≤ t → 0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2) :
    ∃ J : Fin d → ∀ t, TangentSpace I (γ t),
      (∀ i t, t ∈ Icc (0 : ℝ) a → (⟨γ t, J i t⟩ : TangentBundle I M) =
        ⟨cov.expAt p (t • k),
          mfderiv 𝓘(ℝ, E) I (fun u : E ↦ cov.expAt p u) (t • k) (t • W i)⟩) ∧
      let A : Matrix (Fin d) (Fin d) ℝ := fun j i ↦ -pseudoInner ℝ (J i a) (F j a)
      let U : Matrix (Fin d) (Fin d) ℝ :=
        fun j i ↦ -pseudoInner ℝ (cov.covDerivWithin γ (Icc 0 a) (J i) a) (F j a)
      ∀ R : Matrix (Fin d) (Fin d) ℝ, A * R = 1 → Matrix.trace (U * R) < 0 →
        ∃ b > a, o.coneStructure.ChronoLT (γ 0) (γ b) := by
  let tidal (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    fun j i ↦ -pseudoInner ℝ (cov.tidalMap (γ t) (velocity I γ t).2 (F i t)) (F j t)
  have hVel (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) :
      velocityWithin I γ (Icc 0 a) t = velocity I γ t := by
    rw [velocityWithin_subset (subset_univ (Icc (0 : ℝ) a)) (uniqueDiffOn_Icc ha t ht)
      (hGeo.mdifferentiableWithinAt (mem_univ t)), velocityWithin_univ]
  have hm := hcov.isPseudoMetricCompatible
  have hGramAt (t : ℝ) (i j : Fin d) :
      pseudoInner ℝ (F i t) (F j t) = if i = j then -1 else 0 :=
    (hm.inner_eq_of_isParallelOn ordConnected_univ (hParallel i) (hParallel j)
      (mem_univ 0) (mem_univ t)).trans (hGram i j)
  have hParallelVel : cov.IsParallelOn γ univ (fun t ↦ (velocity I γ t).2) := by
    refine hGeo.isParallelOn_velocityWithin.congr fun t _ ↦ ?_
    exact TotalSpace.mk_inj.mp (congrFun (velocityWithin_univ γ) t).symm
  have hOrthAt (t : ℝ) (i : Fin d) : pseudoInner ℝ (velocity I γ t).2 (F i t) = 0 :=
    (hm.inner_eq_of_isParallelOn ordConnected_univ hParallelVel (hParallel i)
      (mem_univ 0) (mem_univ t)).trans ((real_pseudoInner_comm _ _).trans (hOrth i))
  have hColumns (i : Fin d) :=
    hawking_penrose_vertex_screen_jacobi_column hcov k (W i) ha hDomain
      (by simp only [zero_smul, add_zero]; exact hCurve)
      F (fun j ↦ (hParallel j).mono (subset_univ _))
      (fun t ht ↦ by rw [hVel t ht]; exact hScreenDimension t ht)
      (fun t _ ↦ hGramAt t)
      (fun t ht j ↦ by rw [hVel t ht]; exact hOrthAt t j) i (hInitial i)
  choose J hJ using hColumns
  let Y (i : Fin d) (t : ℝ) (j : Fin d) := -pseudoInner ℝ (J i t) (F j t)
  let U (i : Fin d) (t : ℝ) (j : Fin d) :=
    -pseudoInner ℝ (cov.covDerivWithin γ (Icc 0 a) (J i) t) (F j t)
  have hJacobi : ∀ i, PointScreenJacobiEquation tidal 0 a (Y i) (U i) := by
    intro i t ht j
    have hK : hawkingPenroseScreenTidal cov γ 0 a F t = tidal t := by
      ext i j
      change -pseudoInner ℝ (cov.tidalMap (γ t) (velocityWithin I γ (Icc 0 a) t).2 (F j t)) (F i t) =
        -pseudoInner ℝ (cov.tidalMap (γ t) (velocity I γ t).2 (F j t)) (F i t)
      rw [hVel t ht]
    simpa only [Y, U, hK] using (hJ i).1 t ht j
  have hTrace (t : ℝ) (ht : a ≤ t) : 0 ≤ Matrix.trace (tidal t) := by
    have hEq := hawking_penrose_trace_screenTidal_eq_ricci (γ := γ) (a := (0 : ℝ)) (b := t)
      hm F t
    have htPos : 0 < t := ha.trans_le ht
    have hVt : velocityWithin I γ (Icc 0 t) t = velocity I γ t := by
      rw [velocityWithin_subset (subset_univ (Icc (0 : ℝ) t))
        (uniqueDiffOn_Icc htPos t (right_mem_Icc.mpr htPos.le))
        (hGeo.mdifferentiableWithinAt (mem_univ t)), velocityWithin_univ]
    have hEq' := hEq (by rw [hVt]; exact hNull t) hDimension (hGramAt t)
      (by rw [hVt]; exact hOrthAt t)
    have hKt : hawkingPenroseScreenTidal cov γ 0 t F t = tidal t := by
      ext i j
      change -pseudoInner ℝ (cov.tidalMap (γ t) (velocityWithin I γ (Icc 0 t) t).2 (F j t)) (F i t) =
        -pseudoInner ℝ (cov.tidalMap (γ t) (velocity I γ t).2 (F j t)) (F i t)
      rw [hVt]
    rw [hKt, hVt] at hEq'
    rw [hEq']
    exact hRicci t ht
  refine ⟨J, fun i t ht ↦ (hJ i).2.2.2 t ht, ?_⟩
  intro A B R hInv hNegative
  obtain ⟨C, D, hEq, hStart, hNormalized, hNormTrace⟩ :=
    hawking_penrose_normalize_vertex_screen_jacobi hJacobi (fun i ↦ (hJ i).2.1) R hInv
  refine hawking_penrose_null_exit_of_vertex_screen_jacobi_trace γ F hcov hGeo
    (fun _ ↦ BoundarylessManifold.isInteriorPoint) hFuture hParallel hGram hOrth ha
    hEq hStart hNormalized hTrace ?_
  exact hNormTrace.trans_lt hNegative

end SprayInChart

end Coelestis.GeneralRelativity
