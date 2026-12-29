import Coelestis.GeneralRelativity.HawkingPenroseAffineBottleneck
import Coelestis.GeneralRelativity.HawkingPenroseRegularNullWindows
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.ScreenCurvature

/-!
# GR-14 · Intrinsic focusing of complete timelike and null geodesics

For a nonzero causal velocity `k`, the transverse quotient
`kᗮ / (kᗮ ∩ ℝ k)` has a negative-definite metric. It is the full
orthogonal hyperplane in the timelike case, of dimension `n - 1`;
in the null case it has dimension `n - 2`. Parallel transport extends
one negative-orthonormal frame along the affine geodesic.

The trace of the tidal matrix in this frame is the null or timelike
Ricci contraction. A nonzero induced transverse curvature operator
somewhere supplies the strict genericity premise. The same regular
negative-index variations yield an actual fixed-endpoint proper-time
deficit in both causal types.

A further theorem combines this obstruction with compact centered
Avez–Seifert extraction in the globally hyperbolic, boundaryless setting.
The extraction selects a local tangent bundle trivialization from a
convergent subsequence of bottleneck crossings. The relation between the transverse curvature assumption
and the original tensor formulation of genericity, and the construction
of a bottleneck under the general Hawking–Penrose hypotheses, are separate.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Filter Set Module Submodule Matrix
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal

namespace Coelestis.GeneralRelativity

/-- A nonzero timelike velocity removes one transverse dimension and
a nonzero null velocity removes two. -/
theorem hawking_penrose_screen_dimension {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {k : V} (hk : IsCausal k) :
    finrank ℝ (NullScreen k) =
      if pseudoInner ℝ k k = 0 then finrank ℝ V - 2 else finrank ℝ V - 1 := by
  split_ifs with h
  · exact finrank_nullScreen ⟨h, hk.2⟩
  · exact finrank_nullScreen_of_ne_zero h

private theorem exists_causal_orthonormal_screen_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [PseudoInnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hCoindex : coindex V = 1) {k : V} (hk : IsCausal k) :
    ∃ b : Basis (Fin (finrank ℝ (NullScreen k))) ℝ (NullScreen k),
      ∀ i j, screenMetric k (b i) (b j) = if i = j then -1 else 0 := by
  have hs := (toBilinForm_isSymm (E := V)).orthogonalQuotient (ℝ ∙ k)
  have hNondeg := nondegenerate_screenMetric k
  have hNegative : (-screenMetric k).toQuadraticMap.PosDef := by
    apply hs.neg.posDef_of_nondegenerate_of_nonneg
      ⟨fun x hx ↦ hNondeg.1 x fun y ↦ neg_eq_zero.mp (hx y),
       fun y hy ↦ hNondeg.2 y fun x ↦ neg_eq_zero.mp (hy x)⟩
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ x =>
      change 0 ≤ -(pseudoInnerSL (𝕜 := ℝ) (x : V)) x
      rw [pseudoInnerSL_apply, neg_nonneg]
      exact le_of_not_gt fun hx ↦ (IsTimelike.inner_ne_zero hCoindex hx hk)
        ((real_pseudoInner_comm k (x : V)).trans (mem_orthogonal_span_singleton.mp x.property))
  let φ := (finBasis ℝ (NullScreen k)).equivFun
  let _ := NormedAddCommGroup.induced _ _ φ φ.injective
  let _ := NormedSpace.induced ℝ _ _ φ
  let _ : TopologicalSpace (NullScreen k) := TopologicalSpace.induced φ inferInstance
  let _ : PseudoInnerProductSpace ℝ (NullScreen k) :=
    ofBilinForm (screenMetric k) ⟨LinearMap.BilinForm.isSymm_def.mp hs⟩ hNondeg.1
  exact exists_basis_pseudoInner_eq_neg_one
    (fun v hv ↦ neg_pos.mp (hNegative v hv))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] {o : TimeOrientation I M}
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

private theorem screen_curvature_eq_zero_of_zero_frame_pairings
    (hm : cov.IsPseudoMetricCompatible) {x : M} {k : TangentSpace I x} {d : ℕ}
    (Y : Fin d → TangentSpace I x) (hCard : d = finrank ℝ (NullScreen k))
    (hGram : ∀ i j, pseudoInner ℝ (Y i) (Y j) = if i = j then -1 else 0)
    (hOrthogonal : ∀ i, pseudoInner ℝ k (Y i) = 0)
    (hZero : ∀ i j, pseudoInner ℝ (cov.tidalMap x k (Y j)) (Y i) = 0) :
    screenCurvature hm x k = 0 := by
  let e (i : Fin d) : NullScreen k :=
    (screenLine k).mkQ ⟨Y i, mem_orthogonal_span_singleton.mpr (hOrthogonal i)⟩
  have hQuotGram (i j : Fin d) : screenMetric k (e i) (e j) = if i = j then -1 else 0 := by
    simpa [e, screenMetric, pseudoInnerSL_apply (𝕜 := ℝ)] using hGram i j
  have hIndependent : LinearIndependent ℝ e :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := screenMetric k)
      (fun i j hij ↦ (hQuotGram i j).trans (if_neg hij))
      (fun i ↦ by rw [hQuotGram, if_pos rfl]; norm_num)
  let b := basisOfLinearIndependentOfCardEqFinrank' e hIndependent
    (by simpa only [Fintype.card_fin] using hCard)
  have hBasis (i : Fin d) : b i = e i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' e hIndependent _) i
  have hPair (i j : Fin d) : screenMetric k (screenCurvature hm x k (b j)) (b i) = 0 := by
    rw [hBasis j, hBasis i]
    simpa [e, screenCurvature, screenMetric, pseudoInnerSL_apply (𝕜 := ℝ),
      LinearMap.codRestrict_apply] using hZero i j
  refine b.ext fun j ↦ ?_
  rw [LinearMap.zero_apply]
  refine (nondegenerate_screenMetric k).1 _ fun w ↦ ?_
  rw [← b.sum_repr w, map_sum]
  simp only [map_smul, smul_eq_mul, hPair, mul_zero, Finset.sum_const_zero]

/-- Nonnegative Ricci curvature and nonzero transverse curvature obstruct
maximality on sufficiently long windows of any complete future causal
geodesic, including a timelike geodesic. -/
theorem hawking_penrose_eventually_strict_loss_of_intrinsic_causal_curvature
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (γ : ℝ → M) (hg : cov.IsGeodesicOn γ univ) (hint : ∀ t, I.IsInteriorPoint (γ t))
    (hFuture : ∀ t, (velocity I γ t).2 ∈ o.coneStructure.cone (γ t))
    (hRicci : ∀ t, 0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2)
    (hGeneric : ∃ t, screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0)
    (lo hi : ℕ → ℝ) (hLo : Tendsto lo atTop atBot) (hHi : Tendsto hi atTop atTop) :
    ∀ᶠ j in atTop,
      ENNReal.ofReal (lorentzianLength I (fun t : ℝ ↦ γ (lo j + t)) 0 (hi j - lo j)) <
        o.timeSeparation (γ (lo j)) (γ (hi j)) := by
  classical
  let hm := hcov.isPseudoMetricCompatible
  let T (t : ℝ) : TangentSpace I (γ t) := (velocity I γ t).2
  have hCausal (t : ℝ) : IsCausal (T t) := by
    obtain ⟨_, -, h⟩ := o.mem_coneStructure_cone.mp (hFuture t)
    exact h.1
  have hT : cov.IsParallelOn γ univ T := by
    refine hg.isParallelOn_velocityWithin.congr fun t _ ↦ ?_
    exact TotalSpace.mk_inj.mp (congrFun (velocityWithin_univ γ) t).symm
  have hSpeed (t : ℝ) : pseudoInner ℝ (T t) (T t) = pseudoInner ℝ (T 0) (T 0) :=
    hm.inner_eq_of_isParallelOn ordConnected_univ hT hT (mem_univ 0) (mem_univ t)
  let d := finrank ℝ (NullScreen (T 0))
  have hRank (t : ℝ) : d = finrank ℝ (NullScreen (T t)) := by
    dsimp only [d]
    rw [hawking_penrose_screen_dimension (hCausal 0), hawking_penrose_screen_dimension (hCausal t),
      hSpeed t]
    rfl
  obtain ⟨b, hBasis⟩ := exists_causal_orthonormal_screen_basis
    (coindex_eq_one (γ 0)) (hCausal 0)
  choose w hw using fun i ↦ (screenLine (T 0)).mkQ_surjective (b i)
  let Y₀ (i : Fin d) : TangentSpace I (γ 0) := w i
  have hInitOrthogonal (i : Fin d) : pseudoInner ℝ (T 0) (Y₀ i) = 0 :=
    mem_orthogonal_span_singleton.mp (w i).property
  have hInitGram (i j : Fin d) :
      pseudoInner ℝ (Y₀ i) (Y₀ j) = if i = j then -1 else 0 := by
    change screenMetric (T 0) ((screenLine (T 0)).mkQ (w i)) ((screenLine (T 0)).mkQ (w j)) = _
    rw [hw i, hw j, hBasis]
  letI : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  obtain ⟨Y, hParallel, hStart⟩ :=
    cov.exists_isParallelOn_family ordConnected_univ (hg.contMDiffOn_one uniqueDiffOn_univ)
      (mem_univ 0) Y₀
  have hGram (t : ℝ) (i j : Fin d) :
      pseudoInner ℝ (Y i t) (Y j t) = if i = j then -1 else 0 := by
    rw [hm.inner_eq_of_isParallelOn ordConnected_univ (hParallel i) (hParallel j)
      (mem_univ 0) (mem_univ t), hStart i, hStart j, hInitGram]
  have hOrthogonal (t : ℝ) (i : Fin d) : pseudoInner ℝ (T t) (Y i t) = 0 := by
    rw [hm.inner_eq_of_isParallelOn ordConnected_univ hT (hParallel i)
      (mem_univ 0) (mem_univ t), hStart i, hInitOrthogonal]
  let K (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
    fun i j ↦ -pseudoInner ℝ (cov.tidalMap (γ t) (T t) (Y j t)) (Y i t)
  have hCont : Continuous K := continuous_matrix fun i j ↦ by
    change Continuous (-(fun t : ℝ ↦
      pseudoInner ℝ (cov.curvatureTensor (γ t) (Y j t) (T t) (T t)) (Y i t)))
    exact (continuousOn_univ.mp (cov.continuousOn_inner_curvatureTensor (hParallel j).1.continuousOn
      hT.1.continuousOn hT.1.continuousOn (hParallel i).1.continuousOn)).neg
  have hSymmetric (t : ℝ) : (K t)ᵀ = K t := by
    ext i j
    change -pseudoInner ℝ (cov.tidalMap (γ t) (T t) (Y i t)) (Y j t) =
      -pseudoInner ℝ (cov.tidalMap (γ t) (T t) (Y j t)) (Y i t)
    rw [hm.inner_tidalMap_comm hcov.torsion (γ t) (T t) (Y i t) (Y j t),
      real_pseudoInner_comm]
  have hTrace (t : ℝ) : trace (K t) = cov.ricci (γ t) (T t) (T t) := by
    rw [ricci_eq_sum_screen hm (ε := fun _ : Fin d ↦ -1)
      (by simpa only [Fintype.card_fin] using hRank t)
      (fun _ ↦ by norm_num) (hGram t) (hOrthogonal t)]
    simp only [Matrix.trace, Matrix.diag, K, tidalMap_apply, div_neg, div_one]
  have hNonzero : ∃ t, K t ≠ 0 := by
    obtain ⟨t, ht⟩ := hGeneric
    refine ⟨t, fun hZero ↦ ht ?_⟩
    exact screen_curvature_eq_zero_of_zero_frame_pairings hm (fun i ↦ Y i t)
      (hRank t) (hGram t) (hOrthogonal t) (fun i j ↦ by
        have hij := congrFun (congrFun hZero i) j
        exact neg_eq_zero.mp (by simpa only [K, Matrix.zero_apply] using hij))
  exact hawking_penrose_eventually_length_lt_timeSeparation_of_parallel_screen γ Y hcov hg hint
    hFuture hParallel hGram (fun t i ↦ (real_pseudoInner_comm (T t) (Y i t)).trans (hOrthogonal t i))
    hCont hSymmetric (fun t ↦ (hTrace t).symm ▸ hRicci t) hNonzero lo hi hLo hHi

/-- Intrinsic causal focusing excludes a complete affine geodesic that realizes ambient
    time separation on every symmetric integer window. -/
theorem hawking_penrose_no_symmetric_maximizing_windows_under_focusing
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection) (γ : ℝ → M)
    (hLine : cov.IsGeodesicOn γ univ)
    (hFuture : ∀ t, (velocity I γ t).2 ∈ o.coneStructure.cone (γ t))
    (hRicci : ∀ t, 0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2)
    (hGeneric : ∃ t, screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0)
    (hMax : ∀ n : ℕ, ENNReal.ofReal (lorentzianLength I γ (-(n + 1 : ℝ)) (n + 1 : ℝ)) =
      o.timeSeparation (γ (-(n + 1 : ℝ))) (γ (n + 1 : ℝ))) : False := by
  let hi (n : ℕ) : ℝ := n + 1
  let lo (n : ℕ) : ℝ := -hi n
  have hHi : Tendsto hi atTop atTop := by
    have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [tendsto_atTop.1 hNat b] with n hn
    dsimp only [hi]
    linarith
  have hLo : Tendsto lo atTop atBot := tendsto_neg_atTop_atBot.comp hHi
  obtain ⟨n, hStrict⟩ := (hawking_penrose_eventually_strict_loss_of_intrinsic_causal_curvature hcov γ
    hLine (fun _ ↦ BoundarylessManifold.isInteriorPoint) hFuture
    hRicci hGeneric lo hi hLo hHi).exists
  have hHiPos : 0 < hi n := by dsimp only [hi]; positivity
  have hLength : 0 ≤ hi n - lo n := sub_nonneg.mpr ((neg_nonpos.mpr hHiPos.le).trans hHiPos.le)
  have hDifferentiable (t : ℝ) : MDifferentiableAt 𝓘(ℝ) I γ t :=
    mdifferentiableWithinAt_univ.mp (hLine.mdifferentiableWithinAt (mem_univ t))
  have hShift := lorentzianLength_comp_mul_add (γ := γ) (k := 1) (d := lo n)
    zero_lt_one hLength (Eventually.of_forall hDifferentiable)
  have hEndTime : hi n - lo n + lo n = hi n := by ring
  simp only [one_mul, zero_add, hEndTime] at hShift
  have hStrict' : ENNReal.ofReal (lorentzianLength I γ (lo n) (hi n)) <
      o.timeSeparation (γ (lo n)) (γ (hi n)) := by
    rw [← hShift]
    simpa only [add_comm] using hStrict
  exact hStrict'.ne (hMax n)

/-- A chart-local compact bottleneck in a globally hyperbolic spacetime
forces an incomplete causal initial datum if each complete candidate from
the bottleneck has nonnegative Ricci curvature and nontrivial transverse
curvature somewhere along it. -/
theorem hawking_penrose_incomplete_in_globally_hyperbolic_bottleneck
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    {K : Set M} (hChart : K ⊆ e.baseSet)
    (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K)
    (hRicci : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ →
      ∀ t, let γ := cov.maximalGeodesic v
           0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2)
    (hGeneric : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ →
      ∃ t, let γ := cov.maximalGeodesic v
           screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v ≠ univ := by
  by_contra hNo
  have hComplete (v : TangentBundle I M) (hv : v ∈ hawkingPenroseUnitInitialData o e K) :
      cov.geodesicDomain v = univ := by
    by_contra h
    exact hNo ⟨v, hv, h⟩
  obtain ⟨v, hv, hLine, hFuture, hMax⟩ :=
    hawking_penrose_exists_maximizing_windows_of_complete o e hcov hGH hChart hBottleneck hComplete
  exact hawking_penrose_no_symmetric_maximizing_windows_under_focusing hcov (cov.maximalGeodesic v) hLine hFuture
    (hRicci v hv (hComplete v hv)) (hGeneric v hv (hComplete v hv)) hMax

/-- A compact bottleneck in a globally hyperbolic spacetime has an incomplete
causal initial datum if each complete future causal candidate through it has
nonnegative Ricci curvature and nontrivial transverse curvature somewhere. -/
theorem hawking_penrose_incomplete_over_compact_bottleneck
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K)
    (hRicci : ∀ v : TangentBundle I M, v.proj ∈ K → v.2 ∈ o.coneStructure.cone v.proj →
      cov.geodesicDomain v = univ →
      ∀ t, let γ := cov.maximalGeodesic v
           0 ≤ cov.ricci (γ t) (velocity I γ t).2 (velocity I γ t).2)
    (hGeneric : ∀ v : TangentBundle I M, v.proj ∈ K → v.2 ∈ o.coneStructure.cone v.proj →
      cov.geodesicDomain v = univ →
      ∃ t, let γ := cov.maximalGeodesic v
           screenCurvature hcov.isPseudoMetricCompatible (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.proj ∈ K ∧ v.2 ∈ o.coneStructure.cone v.proj ∧
      cov.geodesicDomain v ≠ univ := by
  by_contra hNo
  have hComplete (v : TangentBundle I M) (hv : v.proj ∈ K)
      (hCausal : v.2 ∈ o.coneStructure.cone v.proj) : cov.geodesicDomain v = univ := by
    by_contra h
    exact hNo ⟨v, hv, hCausal, h⟩
  obtain ⟨v, hv, hCausal, hLine, hFuture, hMax⟩ :=
    hawking_penrose_exists_maximizing_windows_over_compact_bottleneck o hcov hGH hBottleneck hComplete
  exact hawking_penrose_no_symmetric_maximizing_windows_under_focusing hcov (cov.maximalGeodesic v) hLine hFuture
    (hRicci v hv hCausal (hComplete v hv hCausal))
    (hGeneric v hv hCausal (hComplete v hv hCausal)) hMax

end Coelestis.GeneralRelativity
