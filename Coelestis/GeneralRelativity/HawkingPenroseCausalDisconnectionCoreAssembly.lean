import Coelestis.GeneralRelativity.HawkingPenroseHorizonNoncompact
import Coelestis.GeneralRelativity.HawkingPenroseAffineLine
import Coelestis.GeneralRelativity.HawkingPenroseConstrainedWindowAssembly
import Coelestis.GeneralRelativity.HawkingPenroseGenericTensor
import Coelestis.GeneralRelativity.HawkingPenroseEdgeless
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Penrose

/-!
# GR-14 · Causal disconnection by the compact future horismos

The horizon and orbit results give a maximal timelike orbit through the
compact horismos whose future lies in the timelike development. An event
on its positive half is timelike before a later development event and is
in the chronological future of the source, so it belongs to the causal
development. Reparametrize both halves and glue them at the source event
to obtain a bi-inextendible timelike curve. The future development
crossing theorem now supplies escaping endpoints and mandatory crossings
for their joining causal curves.

The compact exhaustion produces an ambient maximizing causal line.
Affine rigidity and intrinsic focusing then yield the closed future
trapped surface branch under chronology. The same compact horismos
argument applies to a compact achronal edgeless set. The argument works in the original cones on
a metrizable sigma-compact spacetime.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle
open scoped Topology Manifold ContDiff ENNReal

namespace Coelestis.GeneralRelativity

section ConeVersion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  {C : ConeStructure I M}

/-- Under strong causality the compact horismos of a compact source disconnects escaping
    endpoints in the causal sense used in the Hawking–Penrose argument. -/
theorem hawking_penrose_causal_disconnection_of_compact_horismos
    {v : (x : M) → TangentSpace I x}
    (hv : CMDiff 1 (T% v)) (hb : Manifold.IsTangentToBoundary v)
    (hTimelike : ∀ x, v x ∈ C.timelike.cone x)
    (hClosed : C.IsClosedConeBundle) (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocalFuture : ∀ x, x ∈ closure (C.chronoFuture {x}))
    (hLocalPast : ∀ x, (C.chronoPast {x}).Nonempty)
    {S : Set M} (hS : IsCompact S) (hSNonempty : S.Nonempty)
    (hE : IsCompact (C.horismosFuture S)) :
    ∃ p q : ℕ → M, (∀ n, C.ChronoLT (p n) (q n)) ∧
      (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L) ∧
      ∀ (n : ℕ) (δ : ℝ → M), C.IsCausalCurveOn δ (Icc 0 1) →
        δ 0 = p n → δ 1 = q n → ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ C.horismosFuture S := by
  classical
  let K := C.horismosFuture S
  obtain ⟨x, hx, hFuture, hFutureInf, hStay⟩ := hawking_penrose_horismos_orbit_in_timelike_development
    hv hb hTimelike hClosed hPlain hStrong hLocalFuture hLocalPast hS hSNonempty hE
  let γ := maximalIntegralCurve v x
  let dom := maximalIntegralCurveDomain v x
  have h0 : (0 : ℝ) ∈ dom := zero_mem_maximalIntegralCurveDomain v x
  have hAt : maximalIntegralCurve v x 0 = x := maximalIntegralCurve_zero v x
  have hNonzero (y : M) : v y ≠ 0 := fun h ↦ C.timelike.blunt y (h ▸ hTimelike y)
  have hPast : C.IsTimelikeCurveOn γ (dom ∩ Iic 0) :=
    (ConeStructure.isTimelikeCurveOn_maximalIntegralCurve (C := C) hv hTimelike x).mono inter_subset_left
      ((ordConnected_maximalIntegralCurveDomain v x).inter ordConnected_Iic)
  have hPastInf : IsPastInextendibleOn γ (dom ∩ Iic 0) :=
    (isPastInextendibleIn_inter_Iic h0).2 (isPastInextendibleOn_maximalIntegralCurve hv hb hNonzero x)
  obtain ⟨_, past, hPast0, hPastRay, hPastRayInf, _, _, _⟩ :=
    hawking_penrose_reparametrize_past_timelike_ray inter_subset_right ⟨h0, self_mem_Iic⟩
      hPast hPastInf
  obtain ⟨e, future, hFuture0, hFutureRay, hFutureRayInf, hTrack, _, _⟩ :=
    hawking_penrose_reparametrize_future_timelike_ray inter_subset_right ⟨h0, self_mem_Ici⟩
      hFuture hFutureInf
  have hStayTimelike (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      future t ∈ hawkingPenroseTimelikeFutureDevelopment C K := by
    rw [hTrack ⟨t, ht⟩]
    exact hStay (e ⟨t, ht⟩).2
  have hStayCausal (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      future t ∈ hawkingPenroseFutureDevelopment C K := by
    rcases (mem_Ici.1 ht).eq_or_lt with ht0 | htPos
    · rw [← ht0, hFuture0, hAt]
      intro η _ _ hη
      exact ⟨0, self_mem_Iic, hη.symm ▸ hx⟩
    have hFrom : C.ChronoLT x (future t) := by
      rw [← hAt, ← hFuture0]
      exact hFutureRay.chronoLT_of_lt self_mem_Ici ht htPos
    obtain ⟨a, ha, hax⟩ := hx.1
    have hFromS : future t ∈ C.chronoFuture S :=
      ⟨a, ha, ConeStructure.CausalLE.trans_chronoLT hPlain hax hFrom⟩
    have hu : t + 1 ∈ Ici 0 := mem_Ici.2 ((mem_Ici.1 ht).trans (by linarith))
    exact hawking_penrose_causal_development_before_timelike_development hClosed hPlain
      hStrong hLocalFuture hS hFromS (hFutureRay.chronoLT_of_lt ht hu (by linarith))
      (hStayTimelike (t + 1) hu)
  let joined := (Iic (0 : ℝ)).piecewise past future
  have hJoin : past 0 = future 0 := hPast0.trans hFuture0.symm
  have hCover : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici
  have hJoined : C.IsTimelikeCurveOn joined univ := by
    rw [← hCover]
    exact hPastRay.piecewise hFutureRay subset_rfl subset_rfl self_mem_Iic self_mem_Ici hJoin
  have hJoinedPast : IsPastInextendibleOn joined univ := by
    rw [← hCover]
    exact (isPastInextendibleIn_union_iff subset_rfl self_mem_Iic).2
      (hPastRayInf.congr (piecewise_eqOn _ _ _).symm)
  have hJoinedFuture : IsFutureInextendibleOn joined univ := by
    rw [← hCover]
    exact (isFutureInextendibleIn_union_iff subset_rfl self_mem_Ici).2
      (hFutureRayInf.congr (eqOn_piecewise_Iic hJoin))
  have hJoined0 : joined 0 ∈ K := by
    have hPastAt : past 0 = x := hPast0.trans hAt
    rw [show joined 0 = past 0 from piecewise_eq_of_mem _ _ _ self_mem_Iic, hPastAt]
    exact hx
  have hJoinedLate (R : ℝ) : ∃ t ≥ R, joined t ∈ hawkingPenroseFutureDevelopment C K := by
    let t := max R 0
    have ht : t ∈ Ici (0 : ℝ) := mem_Ici.mpr (le_max_right _ _)
    refine ⟨t, le_max_left _ _, ?_⟩
    change (Iic (0 : ℝ)).piecewise past future t ∈ hawkingPenroseFutureDevelopment C K
    rw [← eqOn_piecewise_Iic hJoin ht]
    exact hStayCausal t ht
  exact hawking_penrose_causal_disconnection_of_development hStrong
    (C.isAchronal_horismosFuture hPlain S) hJoined hJoined0 hJoinedPast hJoinedFuture hJoinedLate

end ConeVersion

open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative

section Lorentzian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [TopologicalSpace.MetrizableSpace M] [SigmaCompactSpace M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "cones" => TimeOrientation.coneStructure o

/-- In a chronological causally geodesically complete Lorentzian manifold under convergence
    and intrinsic transverse genericity, a closed future trapped surface gives a compact
    horismos that every causal curve between the constructed escaping endpoint pairs crosses. -/
theorem hawking_penrose_causal_disconnection_of_closed_future_trapped_surface
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (hChronology : (cones).IsChronological)
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    IsCompact ((cones).horismosFuture (range ι)) ∧
      ∃ p q : ℕ → M, (∀ n, (cones).ChronoLT (p n) (q n)) ∧
        (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L) ∧
        ∀ (n : ℕ) (δ : ℝ → M), (cones).IsCausalCurveOn δ (Icc 0 1) →
          δ 0 = p n → δ 1 = q n → ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ (cones).horismosFuture (range ι) := by
  let hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hStrong := hawking_penrose_strong_causality_of_chronology_complete o hcov hChronology
    hComplete hRicci hGeneric
  let hi := hTrapped.isSpacelikeImmersion
  letI := (hi.metric one_le_two).toPseudoInnerProductSpace
  have hNullRicci (x : M) : NonnegOnNullCone ((Dg).ricci x) := by
    intro k hk
    by_cases hZero : k = 0
    · subst k
      simp
    · exact hRicci x k ⟨hk.ge, hZero⟩
  have hDomain :
      Pullback.lift ι '' o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg
        ⊆ (Dg).expDomain := by
    rintro v ⟨z, hz, rfl⟩
    have hFuture := ((TimeOrientation.mem_normalizedFutureNullNormals _ _).mp hz).1.mem_cone
    change (⟨ι z.proj, z.2⟩ : TangentBundle I M) ∈ (Dg).expDomain
    rw [(Dg).mem_expDomain, hComplete _ hFuture]
    exact mem_univ (1 : ℝ)
  have hHorismos := TimeOrientation.isCompact_horismosFuture_of_normalizedFutureNullNormals_subset_expDomain
    hTrapped hi (fun x _ ↦ hNullRicci x) hDomain
  haveI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  haveI : ParacompactSpace M := inferInstance
  haveI : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  obtain ⟨T, hT⟩ := o.exists_contMDiffSection_mem_timecone 1
  let proper := o.isContinuous_coneStructure.toIsProper
  exact ⟨hHorismos, hawking_penrose_causal_disconnection_of_compact_horismos
    T.contMDiff (isTangentToBoundary_of_boundaryless _) (fun x ↦ o.timecone_subset_timelike x (hT x))
    o.isClosedConeBundle_coneStructure o.isCausallyPlain_coneStructure hStrong
    proper.mem_closure_chronoFuture
    (fun x ↦ Set.Nonempty.of_closure ⟨x, proper.mem_closure_chronoPast x⟩)
    hTrapped.isCompact_range hTrapped.nonempty_range hHorismos⟩

private theorem hawking_penrose_focusing_contradiction_of_disconnection
    (hStrong : (cones).IsStronglyCausalOn (univ : Set M))
    (hComplete : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj → (Dg).geodesicDomain v = univ)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0)
    {K : Set M} (hK : IsCompact K) {p q : ℕ → M}
    (hChrono : ∀ n, (cones).ChronoLT (p n) (q n))
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L)
    (hCross : ∀ (n : ℕ) (δ : ℝ → M), (cones).IsCausalCurveOn δ (Icc 0 1) →
      δ 0 = p n → δ 1 = q n → ∃ t ∈ Icc (0 : ℝ) 1, δ t ∈ K) : False := by
  let hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  obtain ⟨γ, _, hγ, hPast, hFuture, hMax⟩ :=
    hawking_penrose_maximizing_line_through_compact_bottleneck
      o o.isClosedConeBundle_coneStructure o.isCausallyPlain_coneStructure
      hStrong hK hChrono hEscape hCross
  obtain ⟨v, _, hv, hDom, _, _, _, _, _, hAffineMax⟩ :=
    hawking_penrose_affine_of_maximizing_causal_line o hcov
      hStrong.isCausal hComplete hγ hPast hFuture hMax
  let Γ := (Dg).maximalGeodesic v
  have hNontrivial : ((Dg).geodesicDomain v).Nontrivial := by
    rw [hDom]
    exact ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩
  obtain ⟨hLine, hInitial⟩ := (Dg).isGeodesicOn_maximalGeodesic v hNontrivial
  rw [hDom] at hLine hInitial
  have hAtZero : (velocityWithin I Γ univ 0).2 ∈ (cones).cone (Γ 0) :=
    (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (cones).cone w.proj) hInitial).mpr hv
  letI : ContMDiffCovariantDerivative Dg 0 := (Dg).contMDiffCovariantDerivative_zero_of_one
  have hFutureΓ (t : ℝ) : (velocity I Γ t).2 ∈ (cones).cone (Γ t) := by
    have hvAt := hLine.isParallelOn_velocityWithin.mem_cone
      hcov.isPseudoMetricCompatible ordConnected_univ (hLine.contMDiffOn_one uniqueDiffOn_univ)
      (mem_univ 0) (mem_univ t) hAtZero
    change (velocityWithin I Γ univ t).2 ∈ (cones).cone (Γ t) at hvAt
    have he := congrFun (velocityWithin_univ (I := I) Γ) t
    exact (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (cones).cone w.proj) he).mp hvAt
  have hRicciΓ (t : ℝ) : 0 ≤ (Dg).ricci (Γ t) (velocity I Γ t).2 (velocity I Γ t).2 := by
    obtain ⟨_, -, ht⟩ := o.mem_coneStructure_cone.mp (hFutureΓ t)
    exact hRicci _ _ ht.1
  apply hawking_penrose_no_symmetric_maximizing_windows_under_focusing hcov Γ
    hLine hFutureΓ hRicciΓ (hGeneric v hv hDom)
  intro n
  have hNonnegative : 0 ≤ (n + 1 : ℝ) := by positivity
  exact hAffineMax _ _ ((neg_nonpos.mpr hNonnegative).trans hNonnegative)

/-- A compact nonempty source with compact future horismos forces causal geodesic
    incompleteness under chronology, convergence and intrinsic genericity. -/
theorem hawking_penrose_incomplete_of_compact_future_horismos
    {S : Set M} (hS : IsCompact S) (hNonempty : S.Nonempty)
    (hHorismos : (∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ) → IsCompact ((cones).horismosFuture S))
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  by_contra hNo
  have hComplete (v : TangentBundle I M) (hv : v.2 ∈ (cones).cone v.proj) :
      (Dg).geodesicDomain v = univ := by
    by_contra h
    exact hNo ⟨v, hv, h⟩
  let hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hStrong := hawking_penrose_strong_causality_of_chronology_complete o hcov hChronology
    hComplete hRicci hGeneric
  haveI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  haveI : ParacompactSpace M := inferInstance
  haveI : IsManifold I (((1 : ℕ∞) : ℕ∞ω) + 1) M := IsManifold.of_le (n := 3) (by norm_num)
  obtain ⟨T, hT⟩ := o.exists_contMDiffSection_mem_timecone 1
  let proper := o.isContinuous_coneStructure.toIsProper
  have hK := hHorismos hComplete
  obtain ⟨p, q, hChrono, hEscape, hCross⟩ :=
    hawking_penrose_causal_disconnection_of_compact_horismos
      T.contMDiff (isTangentToBoundary_of_boundaryless _) (fun x ↦ o.timecone_subset_timelike x (hT x))
      o.isClosedConeBundle_coneStructure o.isCausallyPlain_coneStructure hStrong
      proper.mem_closure_chronoFuture
      (fun x ↦ Set.Nonempty.of_closure ⟨x, proper.mem_closure_chronoPast x⟩)
      hS hNonempty hK
  exact hawking_penrose_focusing_contradiction_of_disconnection o hStrong hComplete hRicci hGeneric
    hK hChrono hEscape hCross

/-- The compact achronal edgeless-set alternative of Hawking–Penrose. -/
theorem hawking_penrose_incomplete_of_compact_achronal_edgeless
    {S : Set M} (hS : IsCompact S) (hNonempty : S.Nonempty)
    (hAchronal : (cones).IsAchronal S) (hEdgeless : hawkingPenroseCausalEdge cones S = ∅)
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  refine hawking_penrose_incomplete_of_compact_future_horismos o hS hNonempty
    (fun hComplete ↦ ?_) hChronology hRicci hGeneric
  let hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hStrong := hawking_penrose_strong_causality_of_chronology_complete
    o hcov hChronology hComplete hRicci hGeneric
  let proper := o.isContinuous_coneStructure.toIsProper
  rw [hawking_penrose_horismosFuture_eq_of_achronal_edgeless
    o.isCausallyPlain_coneStructure hStrong proper.mem_closure_chronoPast
    proper.mem_closure_chronoFuture hS.isClosed hAchronal hEdgeless]
  exact hS

/-- The closed future trapped surface branch of Hawking–Penrose yields
    an incomplete causal geodesic under chronology, Ricci convergence
    and intrinsic transverse genericity. -/
theorem hawking_penrose_incomplete_of_closed_future_trapped_surface
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  by_contra hNo
  have hComplete (v : TangentBundle I M) (hv : v.2 ∈ (cones).cone v.proj) :
      (Dg).geodesicDomain v = univ := by
    by_contra h
    exact hNo ⟨v, hv, h⟩
  let hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hStrong := hawking_penrose_strong_causality_of_chronology_complete o hcov hChronology
    hComplete hRicci hGeneric
  obtain ⟨hK, p, q, hChrono, hEscape, hCross⟩ :=
    hawking_penrose_causal_disconnection_of_closed_future_trapped_surface
      o hTrapped hChronology hComplete hRicci hGeneric
  exact hawking_penrose_focusing_contradiction_of_disconnection o hStrong hComplete hRicci hGeneric
    hK hChrono hEscape hCross

/-- The chronological trapped-surface branch with genericity expressed as the
    classical twice-antisymmetrized curvature tensor. -/
theorem hawking_penrose_incomplete_of_closed_future_trapped_surface_classical_generic
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (hChronology : (cones).IsChronological)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           let k := (velocity I γ t).2
           hawkingPenroseGenericTensor (hawkingPenroseTidalPairing Dg (γ t) k) k ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  refine hawking_penrose_incomplete_of_closed_future_trapped_surface o hTrapped hChronology hRicci ?_
  intro v hv hDom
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

end Lorentzian

end Coelestis.GeneralRelativity
