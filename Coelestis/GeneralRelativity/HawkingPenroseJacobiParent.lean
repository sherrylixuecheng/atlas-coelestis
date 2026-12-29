import Coelestis.GeneralRelativity.HawkingPenroseCausalDisconnectionCoreAssembly
import Coelestis.GeneralRelativity.HawkingPenrosePointCompactHorismosAssembly
import Coelestis.GeneralRelativity.HawkingPenrosePointJacobi

/-!
# GR-14 · Hawking–Penrose with the vertex Jacobi point alternative

The point condition is measured from the differential of the point
exponential. Each normalized null ray has a chronological exit, a
transverse focal hit, or negative regular screen Jacobi expansion.
The latter uses the trace of the covariant slope multiplied by the
inverse of the screen value. The formulation uses no spacelike cut
or divergence of a differentiable angular null field.

The other two alternatives are the compact achronal edgeless set and
closed trapped surface. Point reconvergence and trapping may occur
in either time orientation. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Manifold Bundle Filter Matrix Module
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold ContDiff Topology

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M]

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "ray[" p "," k "]" =>
  CovariantDerivative.maximalGeodesic Dg (⟨p, k⟩ : TangentBundle I M)

/-- Parallel negative-orthonormal screen frame on a complete vertex ray.
    The initial vectors are written in the tangent fibre at the vertex. -/
structure HawkingPenroseVertexScreenFrame {p : M} (k : TangentSpace I p) (d : ℕ) where
  field : Fin d → ∀ t, TangentSpace I (ray[p, k] t)
  initial : Fin d → TangentSpace I p
  initial_eq : ∀ i, (⟨ray[p, k] 0, field i 0⟩ : TangentBundle I M) = ⟨p, initial i⟩
  parallel : ∀ i, (Dg).IsParallelOn (ray[p, k]) univ (field i)
  dimension : Module.finrank ℝ E = d + 2
  gram : ∀ i j, pseudoInner ℝ (field i 0) (field j 0) = if i = j then -1 else 0
  orthogonal : ∀ i, pseudoInner ℝ (field i 0) (velocity I (ray[p, k]) 0).2 = 0

/-- Every complete Lorentzian null ray has a frame of the rank used by
    the focal and regular Jacobi measurements. -/
theorem hawking_penrose_nonempty_vertex_screen_frame {p : M} {k : TangentSpace I p}
    (hk : IsNull k) (hComplete : (Dg).geodesicDomain ⟨p, k⟩ = univ) :
    Nonempty (HawkingPenroseVertexScreenFrame k (Module.finrank ℝ E - 2)) := by
  let γ := ray[p, k]
  have hNontrivial : ((Dg).geodesicDomain (⟨p, k⟩ : TangentBundle I M)).Nontrivial := by
    rw [hComplete]
    exact ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩
  obtain ⟨hGeo, hAtZero⟩ := (Dg).isGeodesicOn_maximalGeodesic ⟨p, k⟩ hNontrivial
  rw [hComplete] at hGeo hAtZero
  have hV0 : velocity I γ 0 = (⟨p, k⟩ : TangentBundle I M) := by
    simpa only [velocityWithin_univ] using hAtZero
  have hBase : γ 0 = p := congrArg TotalSpace.proj hV0
  have hNull : IsNull (velocity I γ 0).2 := by
    refine ⟨(pseudoInner_eq_of_tangentBundle_eq hV0 hV0).trans hk.1, ?_⟩
    intro hZero
    have hZeroBundle : (⟨γ 0, (velocity I γ 0).2⟩ : TangentBundle I M) =
        (⟨γ 0, 0⟩ : TangentBundle I M) :=
      congrArg (fun v : TangentSpace I (γ 0) ↦ (⟨γ 0, v⟩ : TangentBundle I M)) hZero
    exact hk.2 (TotalSpace.mk_inj.mp (hV0.symm.trans (hZeroBundle.trans
      (congrArg (fun x : M ↦ (⟨x, 0⟩ : TangentBundle I M)) hBase))))
  obtain ⟨e, hOrth, hGram⟩ := PseudoRiemannian.exists_screen_basis hNull
  letI : ContMDiffCovariantDerivative Dg 0 := (Dg).contMDiffCovariantDerivative_zero_of_one
  obtain ⟨V, hParallel, hV⟩ := (Dg).exists_isParallelOn_family ordConnected_univ
    (hGeo.contMDiffOn_one uniqueDiffOn_univ) (mem_univ (0 : ℝ)) e
  have hRep (q : M) (h : q = p) (w : TangentSpace I q) :
      ∃ u : TangentSpace I p, (⟨q, w⟩ : TangentBundle I M) = ⟨p, u⟩ := by
    subst q
    exact ⟨w, rfl⟩
  choose W hW using fun i ↦ hRep (γ 0) hBase (V i 0)
  have hIncl : Submodule.span ℝ {k} ≤ orthogonalHyperplane k :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (mem_orthogonal_span_singleton.2 hk.1)
  have hRank := Submodule.finrank_mono hIncl
  have hCodim := LinearMap.BilinForm.finrank_orthogonal
    (toBilinForm_nondegenerate (E := TangentSpace I p)) (Submodule.span ℝ {k})
  rw [finrank_span_singleton hk.2] at hRank hCodim
  change 1 ≤ Module.finrank ℝ (orthogonalHyperplane k) at hRank
  change Module.finrank ℝ (orthogonalHyperplane k) = Module.finrank ℝ E - 1 at hCodim
  refine ⟨⟨V, W, hW, hParallel, by omega, ?_, ?_⟩⟩
  · intro i j
    rw [hV i, hV j]
    exact hGram i j
  · intro i
    rw [hV i]
    exact (real_pseudoInner_comm _ _).trans (hOrth i)

/-- The actual differential of the exponential with respect to a vertex
    direction, written as a tangent-bundle vector. -/
noncomputable def hawkingPenroseVertexExponentialField
    {p : M} (k w : TangentSpace I p) (t : ℝ) : TangentBundle I M :=
  ⟨(Dg).expAt p (t • k), mfderiv 𝓘(ℝ, E) I (fun u : E ↦ (Dg).expAt p u) (t • k) (t • w)⟩

/-- A nontrivial transverse angular mode has zero projected value at a
    positive affine parameter. -/
def HawkingPenroseVertexScreenHit {p : M} (k : TangentSpace I p) : Prop :=
  ∃ d : ℕ, ∃ F : HawkingPenroseVertexScreenFrame k d, ∃ a : ℝ, 0 < a ∧
    ∃ w : TangentSpace I p, pseudoInner ℝ k w = 0 ∧
      (∃ i, pseudoInner ℝ w (F.initial i) ≠ 0) ∧
      ∃ v : TangentSpace I (ray[p, k] a),
        (⟨ray[p, k] a, v⟩ : TangentBundle I M) = hawkingPenroseVertexExponentialField k w a ∧
        ∀ i, pseudoInner ℝ v (F.field i a) = 0

/-- The regular screened exponential has negative Jacobi expansion at a
    positive affine parameter. The normalized trace uses the covariant slope
    on the same interval on which the exponential columns are specified. -/
def HawkingPenroseVertexNegativeJacobiExpansion {p : M} (k : TangentSpace I p) : Prop :=
  ∃ d : ℕ, ∃ F : HawkingPenroseVertexScreenFrame k d, ∃ a : ℝ, 0 < a ∧
    ∃ J : Fin d → ∀ t, TangentSpace I (ray[p, k] t),
      (∀ i t, t ∈ Icc (0 : ℝ) a → (⟨ray[p, k] t, J i t⟩ : TangentBundle I M) =
        hawkingPenroseVertexExponentialField k (F.initial i) t) ∧
      let A : Matrix (Fin d) (Fin d) ℝ := fun j i ↦ -pseudoInner ℝ (J i a) (F.field j a)
      let U : Matrix (Fin d) (Fin d) ℝ :=
        fun j i ↦ -pseudoInner ℝ ((Dg).covDerivWithin (ray[p, k]) (Icc 0 a) (J i) a) (F.field j a)
      ∃ R : Matrix (Fin d) (Fin d) ℝ, A * R = 1 ∧ Matrix.trace (U * R) < 0

/-- Each normalized null generator exits chronologically or reconverges
    according to the point-exponential screen test. -/
def HawkingPenrosePointJacobiAlternative (o : TimeOrientation I M) (p : M) : Prop :=
  ∀ k ∈ hawkingPenrosePointNullDirections o p,
    (∃ t : ℝ, 0 < t ∧ o.coneStructure.ChronoLT p (ray[p, k] t)) ∨
    HawkingPenroseVertexScreenHit k ∨ HawkingPenroseVertexNegativeJacobiExpansion k

private theorem hawking_penrose_null_exit_of_point_jacobi_alternative
    (o : TimeOrientation I M) {p : M} {k : TangentSpace I p}
    (hk : k ∈ hawkingPenrosePointNullDirections o p)
    (hComplete : (Dg).geodesicDomain ⟨p, k⟩ = univ)
    (hRicci : ∀ x (w : TangentSpace I x), IsCausal w → 0 ≤ (Dg).ricci x w w)
    (hAlt : (∃ t : ℝ, 0 < t ∧ o.coneStructure.ChronoLT p (ray[p, k] t)) ∨
      HawkingPenroseVertexScreenHit k ∨ HawkingPenroseVertexNegativeJacobiExpansion k) :
    ∃ t : ℝ, 0 < t ∧ o.coneStructure.ChronoLT p (ray[p, k] t) := by
  let γ := ray[p, k]
  let hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  let hm := hcov.isPseudoMetricCompatible
  change @Norm.norm E inferInstance k = 1 ∧
    k ∈ o.coneStructure.cone p ∧ pseudoInner ℝ k k = 0 at hk
  obtain ⟨_, hkFuture, hkNull⟩ := hk
  have hDom (t : ℝ) : t ∈ (Dg).geodesicDomain ⟨p, k⟩ := by
    rw [hComplete]
    exact mem_univ t
  have hNontrivial : ((Dg).geodesicDomain (⟨p, k⟩ : TangentBundle I M)).Nontrivial :=
    ⟨0, hDom 0, 1, hDom 1, zero_ne_one⟩
  obtain ⟨hGeo, hInitial⟩ := (Dg).isGeodesicOn_maximalGeodesic ⟨p, k⟩ hNontrivial
  rw [hComplete] at hGeo hInitial
  have hAtZero : (velocityWithin I γ univ 0).2 ∈ o.coneStructure.cone (γ 0) :=
    (congrArg (fun v : TangentBundle I M ↦ v.2 ∈ o.coneStructure.cone v.proj) hInitial).mpr hkFuture
  have hVelocity (b t : ℝ) (hb : 0 < b) (ht : t ∈ Icc (0 : ℝ) b) :
      velocityWithin I γ (Icc 0 b) t = velocity I γ t := by
    rw [velocityWithin_subset (subset_univ (Icc (0 : ℝ) b)) (uniqueDiffOn_Icc hb t ht)
      (hGeo.mdifferentiableWithinAt (mem_univ t)), velocityWithin_univ]
  letI : ContMDiffCovariantDerivative Dg 0 := (Dg).contMDiffCovariantDerivative_zero_of_one
  have hFuture (t : ℝ) : (velocity I γ t).2 ∈ o.coneStructure.cone (γ t) := by
    have hvAt := hGeo.isParallelOn_velocityWithin.mem_cone
      hm ordConnected_univ (hGeo.contMDiffOn_one uniqueDiffOn_univ) (mem_univ 0) (mem_univ t) hAtZero
    change (velocityWithin I γ univ t).2 ∈ o.coneStructure.cone (γ t) at hvAt
    have he := congrFun (velocityWithin_univ (I := I) γ) t
    exact (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ o.coneStructure.cone z.proj) he).mp hvAt
  have hCausal (t : ℝ) : IsCausal (velocity I γ t).2 := by
    obtain ⟨_, _, hC⟩ := o.mem_coneStructure_cone.mp (hFuture t)
    exact hC.1
  have hT : (Dg).IsParallelOn γ univ (fun t ↦ (velocity I γ t).2) := by
    refine hGeo.isParallelOn_velocityWithin.congr fun t _ ↦ ?_
    exact TotalSpace.mk_inj.mp (congrFun (velocityWithin_univ (I := I) γ) t).symm
  have hNull (t : ℝ) : IsNull (velocity I γ t).2 := by
    have hV0 : velocity I γ 0 = (⟨p, k⟩ : TangentBundle I M) := by
      simpa only [velocityWithin_univ] using hInitial
    refine ⟨?_, (hCausal t).2⟩
    exact (hm.inner_eq_of_isParallelOn ordConnected_univ hT hT (mem_univ 0) (mem_univ t)).trans
      ((pseudoInner_eq_of_tangentBundle_eq hV0 hV0).trans hkNull)
  have hFrameRank {d : ℕ} (F : HawkingPenroseVertexScreenFrame k d) (t : ℝ) :
      d = Module.finrank ℝ (NullScreen (velocity I γ t).2) := by
    rw [finrank_nullScreen (hNull t)]
    change d = Module.finrank ℝ E - 2
    have hDim := F.dimension
    omega
  rcases hAlt with hExit | hHit | hTrace
  · exact hExit
  · unfold HawkingPenroseVertexScreenHit at hHit
    obtain ⟨d, F, a, ha, w, hw, ⟨i, hi⟩, v, hv, hProj⟩ := hHit
    let b := a + 1
    have hab : a < b := by dsimp [b]; linarith
    have hb := ha.trans hab
    have hZero : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
    have hRay : (fun t : ℝ ↦ (maximalIntegralCurve (Dg).geodesicSpray
        (⟨p, k + (0 : ℝ) • w⟩ : TangentBundle I M) t).proj) = γ := by
      have hk0 : k + (0 : ℝ) • w = k := by rw [zero_smul, add_zero]
      rw [hk0] <;> rfl
    have hExit := hawking_penrose_null_exit_of_vertex_exponential_screen_hit hcov k w hw
      ha hab (hDom b) hRay
      (by rw [hVelocity b 0 hb hZero]; exact hFuture 0) F.field
      (fun j ↦ (F.parallel j).mono (subset_univ _))
      (fun t ht ↦ by rw [hVelocity b t hb ht]; exact hFrameRank F t)
      (fun t _ j l ↦
        (hm.inner_eq_of_isParallelOn ordConnected_univ (F.parallel j) (F.parallel l)
          (mem_univ 0) (mem_univ t)).trans (F.gram j l))
      (fun t ht j ↦ by
        rw [hVelocity b t hb ht]
        exact (hm.inner_eq_of_isParallelOn ordConnected_univ hT (F.parallel j)
          (mem_univ 0) (mem_univ t)).trans ((real_pseudoInner_comm _ _).trans (F.orthogonal j)))
      ⟨i, F.initial i, F.initial_eq i, hi⟩
      ⟨v, hv, hProj⟩
    exact ⟨b, hb, by simpa only [γ, CovariantDerivative.maximalGeodesic_zero] using hExit⟩
  · unfold HawkingPenroseVertexNegativeJacobiExpansion at hTrace
    obtain ⟨d, F, a, ha, J, hJ, hTail⟩ := hTrace
    dsimp only at hTail
    obtain ⟨R, hInv, hExp⟩ := hTail
    obtain ⟨Jtrue, hJtrue, hExit⟩ := hawking_penrose_vertex_exponential_optical_trace hcov k ha
      (hDom a) (show ray[p, k] = γ by rfl) hGeo (hFuture 0) F.field F.initial F.initial_eq F.parallel
      (fun t ↦ (hNull t).1) F.dimension (fun t _ ↦ hFrameRank F t) F.gram F.orthogonal
      (fun t _ ↦ hRicci _ _ (hCausal t))
    have haMem : a ∈ Icc (0 : ℝ) a := ⟨ha.le, le_rfl⟩
    have hAgree (i : Fin d) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : Jtrue i t = J i t :=
      TotalSpace.mk_inj.mp ((hJtrue i t ht).trans (hJ i t ht).symm)
    have hDAgree (i : Fin d) :
        (Dg).covDerivWithin γ (Icc 0 a) (Jtrue i) a = (Dg).covDerivWithin γ (Icc 0 a) (J i) a :=
      (Dg).covDerivWithin_congr (hAgree i) (hAgree i a haMem)
    obtain ⟨b, hab, hChrono⟩ := hExit R
      (by simpa only [hAgree _ a haMem] using hInv)
      (by simpa only [hDAgree] using hExp)
    exact ⟨b, ha.trans hab, by simpa only [γ, CovariantDerivative.maximalGeodesic_zero] using hChrono⟩

section Parent

variable [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]

/-- Under causal completeness, all point Jacobi routes give a common compact
    future horismos via the compact set of normalized directions. -/
theorem hawking_penrose_isCompact_point_horismos_of_jacobi_alternative
    (o : TimeOrientation I M) {p : M} (hPoint : HawkingPenrosePointJacobiAlternative o p)
    (hComplete : ∀ k ∈ hawkingPenrosePointNullDirections o p, (Dg).geodesicDomain ⟨p, k⟩ = univ)
    (hRicci : ∀ x (w : TangentSpace I x), IsCausal w → 0 ≤ (Dg).ricci x w w) :
    IsCompact (o.coneStructure.horismosFuture {p}) := by
  exact hawking_penrose_isCompact_point_horismos_of_null_exit o p hComplete
    (fun k hk ↦ hawking_penrose_null_exit_of_point_jacobi_alternative o hk
      (hComplete k hk) hRicci (hPoint k hk))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

/-- The three Hawking–Penrose alternatives with cut-free point reconvergence
    measured by the vertex Jacobi field. The point assertion uses screened
    exponential focality and the regular Jacobi trace. -/
theorem hawking_penrose_incomplete_of_three_jacobi_alternatives
    (o : TimeOrientation I M)
    (hChronology : o.coneStructure.IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, IsCausal v.2 → (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           let k := (velocity I γ t).2
           hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0)
    (hAlternative :
      (∃ S : Set M, IsCompact S ∧ S.Nonempty ∧ o.coneStructure.IsAchronal S ∧
        hawkingPenroseCausalEdge o.coneStructure S = ∅) ∨
      (∃ ι : N → M, o.IsClosedFutureTrappedSurface J ι ∨ (-o).IsClosedFutureTrappedSurface J ι) ∨
      (∃ p : M, HawkingPenrosePointJacobiAlternative o p ∨
        HawkingPenrosePointJacobiAlternative (-o) p)) :
    ∃ v : TangentBundle I M, IsCausal v.2 ∧ (Dg).geodesicDomain v ≠ univ := by
  have hCausal (orientation : TimeOrientation I M) (v : TangentBundle I M)
      (hv : v.2 ∈ orientation.coneStructure.cone v.proj) : IsCausal v.2 := by
    obtain ⟨_, -, hk⟩ := orientation.mem_coneStructure_cone.1 hv
    exact hk.1
  have hScreen (v : TangentBundle I M) (hv : IsCausal v.2) (hDom : (Dg).geodesicDomain v = univ) :
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0 := by
    obtain ⟨t, ht⟩ := hGeneric v hv hDom
    let γ := (Dg).maximalGeodesic v
    let k : TangentSpace I (γ t) := (velocity I γ t).2
    have hTensor : hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0 := ht
    have hk : k ≠ 0 := fun hZero ↦ hTensor (by
      funext a b c d
      simp only [hawkingPenroseGenericTensor, hZero, pseudoInner_zero_left, zero_mul,
        sub_self, zero_div, Pi.zero_apply])
    exact ⟨t, (hawking_penrose_genericTensor_ne_zero_iff_screenCurvature Dg
      (isPseudoMetricCompatible_pseudoLeviCivitaConnection I) hk).mp hTensor⟩
  have hPointCase (orientation : TimeOrientation I M) (hChron : orientation.coneStructure.IsChronological)
      (p : M) (hPoint : HawkingPenrosePointJacobiAlternative orientation p) :
      ∃ v : TangentBundle I M, IsCausal v.2 ∧ (Dg).geodesicDomain v ≠ univ := by
    obtain ⟨v, hv, hDom⟩ := hawking_penrose_incomplete_of_compact_future_horismos orientation
      isCompact_singleton ⟨p, mem_singleton p⟩
      (fun hComplete ↦ hawking_penrose_isCompact_point_horismos_of_jacobi_alternative orientation
        hPoint (fun k hk ↦ hComplete ⟨p, k⟩ hk.2.1) hRicci)
      hChron hRicci (fun v hv ↦ hScreen v (hCausal orientation v hv))
    exact ⟨v, hCausal orientation v hv, hDom⟩
  have hReversed : (-o).coneStructure.IsChronological := by
    rw [TimeOrientation.coneStructure_neg]
    exact o.coneStructure.isChronological_reverse_iff.2 hChronology
  rcases hAlternative with hEdgeless | hTrapped | ⟨p, hPoint | hPoint⟩
  · obtain ⟨S, hS, hNonempty, hAchronal, hEdge⟩ := hEdgeless
    obtain ⟨v, hv, hDom⟩ := hawking_penrose_incomplete_of_compact_achronal_edgeless
      o hS hNonempty hAchronal hEdge hChronology hRicci (fun v hv ↦ hScreen v (hCausal o v hv))
    exact ⟨v, hCausal o v hv, hDom⟩
  · obtain ⟨ι, hTrap | hTrap⟩ := hTrapped
    · obtain ⟨v, hv, hDom⟩ := hawking_penrose_incomplete_of_closed_future_trapped_surface
        o hTrap hChronology hRicci (fun v hv ↦ hScreen v (hCausal o v hv))
      exact ⟨v, hCausal o v hv, hDom⟩
    · obtain ⟨v, hv, hDom⟩ := hawking_penrose_incomplete_of_closed_future_trapped_surface
        (-o) hTrap hReversed hRicci (fun v hv ↦ hScreen v (hCausal (-o) v hv))
      exact ⟨v, hCausal (-o) v hv, hDom⟩
  · exact hPointCase o hChronology p hPoint
  · exact hPointCase (-o) hReversed p hPoint

end Parent

end Coelestis.GeneralRelativity
