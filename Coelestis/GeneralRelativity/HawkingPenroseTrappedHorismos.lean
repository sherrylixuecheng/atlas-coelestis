import Coelestis.GeneralRelativity.HawkingPenroseHorismosBottleneck
import Coelestis.GeneralRelativity.HawkingPenroseCausalScreenFocusing
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.Penrose

/-!
# GR-14 · A trapped horismos gives actual Avez–Seifert windows

A bi-inextendible timelike curve through a point of a compact source
supplies the endpoint pairs. Global hyperbolicity in the reversed time
orientation makes its past leave the causal future of the source.
Its future already lies in the chronological future. Both ends escape
every compact set. The closed causal future and open chronological
future therefore force every joining path to meet the actual horismos.

For a closed future trapped immersion, the vendored null-normal comparison
makes the horismos compact if the normalized normals reach affine time one.
Assuming complete causal geodesics supplies this condition. The compact
horismos then gives the bottleneck for the intrinsic causal focusing
argument. The conclusion does not require a noncompact Cauchy surface.

The ambient setting is boundaryless, metrizable and globally hyperbolic.
A convergent subsequence of crossings chooses a local tangent chart,
so the entire horismos need not lie in one trivialization. Curvature
genericity is a nonzero intrinsic transverse tidal operator along each
complete future causal geodesic.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Set Filter Manifold TopologicalSpace
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [TopologicalSpace.MetrizableSpace M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)

local notation "cones" => TimeOrientation.coneStructure o

/-- In globally hyperbolic Lorentzian geometry, the compact future
horismos of a nonempty compact source gives a bottleneck for the
actual chronological relation. -/
theorem hawking_penrose_actual_horismos_bottleneck
    (hGH : (cones).IsGloballyHyperbolic)
    {A : Set M} (hA : IsCompact A) (hNonempty : A.Nonempty)
    (hHorismos : IsCompact ((cones).horismosFuture A)) :
    CompactTimeBottleneck (cones).ChronoLT ((cones).horismosFuture A) := by
  letI : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    .of_le (n := 2) zero_le
  let proper := o.isContinuous_coneStructure.toIsProper
  have hLocal (x : M) : ((cones).chronoPast {x}).Nonempty ∧ ((cones).chronoFuture {x}).Nonempty :=
    ⟨Set.Nonempty.of_closure ⟨x, proper.mem_closure_chronoPast x⟩,
     Set.Nonempty.of_closure ⟨x, proper.mem_closure_chronoFuture x⟩⟩
  obtain ⟨x, hx⟩ := hNonempty
  obtain ⟨γ, hZero, hTimelike, hPast, hFuture⟩ := (cones).exists_isTimelikeCurveOn_univ hLocal x
  have hReversed : (cones).reverse.IsCausalCurveOn (fun t : ℝ ↦ γ (-t)) univ := by
    simpa only [preimage_univ] using hTimelike.isCausalCurveOn.comp_neg
  have hPastReversed : IsFutureInextendibleOn (fun t : ℝ ↦ γ (-t)) univ := by
    simpa only [preimage_univ] using isFutureInextendibleIn_comp_neg_iff.2 hPast
  have hEventuallyOutside : ∀ᶠ t : (univ : Set ℝ) in atTop, γ (-(t : ℝ)) ∉ (cones).causalFuture A := by
    simpa only [(cones).reverse_causalPast] using
      hGH.reverse.eventually_notMem_causalPast hA hReversed hPastReversed
  obtain ⟨T, hOutside⟩ := eventually_atTop.1 hEventuallyOutside
  let R := max (T : ℝ) 0
  let past (n : ℕ) : ℝ := R + (n + 1 : ℝ)
  let future (n : ℕ) : ℝ := 0 + (n + 1 : ℝ)
  let p (n : ℕ) := γ (-past n)
  let q (n : ℕ) := γ (future n)
  have hPastPos (n : ℕ) : 0 < past n := by
    exact add_pos_of_nonneg_of_pos (le_max_right _ _) (by positivity)
  have hFuturePos (n : ℕ) : 0 < future n := by dsimp only [future]; positivity
  have hFrom (n : ℕ) : p n ∉ (cones).causalFuture A := by
    have hBound : (T : ℝ) ≤ past n := (le_max_left _ _).trans
      (le_add_of_nonneg_right (by positivity))
    exact hOutside (⟨past n, mem_univ _⟩ : (univ : Set ℝ)) hBound
  have hTo (n : ℕ) : q n ∈ (cones).chronoFuture A := by
    refine ⟨x, hx, ?_⟩
    rw [← hZero]
    exact hTimelike.chronoLT_of_lt (mem_univ 0) (mem_univ _) (hFuturePos n)
  have hOrdered (n : ℕ) : (cones).ChronoLT (p n) (q n) :=
    hTimelike.chronoLT_of_lt (mem_univ _) (mem_univ _)
      ((neg_neg_of_pos (hPastPos n)).trans (hFuturePos n))
  have hSample (shift : ℝ) : Tendsto
      (fun n : ℕ ↦ (⟨shift + (n + 1 : ℝ), mem_univ _⟩ : (univ : Set ℝ))) atTop atTop := by
    have hNat : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun t ↦ ?_
    filter_upwards [tendsto_atTop.1 hNat ((t : ℝ) - shift - 1)] with n hn
    change (t : ℝ) ≤ shift + ((n : ℝ) + 1)
    linarith
  have hEscape (L : Set M) (hL : IsCompact L) :
      ∀ᶠ n in atTop, p n ∉ L ∧ q n ∉ L := by
    filter_upwards [(hSample R).eventually (hGH.reverse.eventually_notMem_causalPast
      hL hReversed hPastReversed),
      (hSample 0).eventually (hGH.eventually_notMem_causalPast hL hTimelike.isCausalCurveOn hFuture)]
      with n hp hq
    exact ⟨fun hn ↦ hp ⟨p n, hn, (cones).reverse.causalLE_refl _⟩,
      fun hn ↦ hq ⟨q n, hn, (cones).causalLE_refl _⟩⟩
  have hPaths (n : ℕ) : Nonempty (Path (p n) (q n)) := by
    obtain ⟨δ, hδ, hStart, hEnd⟩ := hOrdered n
    exact ⟨⟨⟨fun t ↦ δ t, continuousOn_iff_continuous_domRestrict.mp hδ.continuousOn⟩,
      hStart, hEnd⟩⟩
  exact hawking_penrose_horismos_bottleneck (cones).ChronoLT
    (hGH.isCausallySimple.isClosed_causalFuture hA) ((cones).isOpen_chronoFuture A)
    ((cones).chronoFuture_subset_causalFuture A) hHorismos p q hOrdered hEscape hFrom hTo hPaths

local notation "Dg" => pseudoLeviCivitaConnection I M

/-- A closed future trapped surface forces causal geodesic incompleteness
in a globally hyperbolic spacetime under causal convergence and intrinsic
transverse genericity. The tangent chart is chosen along a subsequence. -/
theorem hawking_penrose_incomplete_of_trapped_surface_globally_hyperbolic
    (hGH : (cones).IsGloballyHyperbolic)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  classical
  by_contra hNo
  have hComplete (v : TangentBundle I M) (hv : v.2 ∈ (cones).cone v.proj) :
      (Dg).geodesicDomain v = univ := by
    by_contra h
    exact hNo ⟨v, hv, h⟩
  let hi := hTrapped.isSpacelikeImmersion
  letI := (hi.metric one_le_two).toPseudoInnerProductSpace
  have hNullRicci (x : M) : NonnegOnNullCone ((Dg).ricci x) := by
    intro k hNull
    by_cases hk : k = 0
    · subst k
      simp
    · exact hRicci x k ⟨hNull.ge, hk⟩
  have hNormalDomain :
      Pullback.lift ι '' o.normalizedFutureNullNormals (hi.isIsometricImmersion one_le_two) Dg
        ⊆ (Dg).expDomain := by
    rintro v ⟨z, hz, rfl⟩
    have hCausal := ((TimeOrientation.mem_normalizedFutureNullNormals _ _).mp hz).1.mem_cone
    change (⟨ι z.proj, z.2⟩ : TangentBundle I M) ∈ (Dg).expDomain
    rw [(Dg).mem_expDomain, hComplete _ hCausal]
    exact mem_univ (1 : ℝ)
  have hHorismos := TimeOrientation.isCompact_horismosFuture_of_normalizedFutureNullNormals_subset_expDomain
    hTrapped hi (fun x _ ↦ hNullRicci x) hNormalDomain
  have hBottleneck := hawking_penrose_actual_horismos_bottleneck o hGH
    hTrapped.isCompact_range hTrapped.nonempty_range hHorismos
  let hcov := isPseudoLeviCivitaConnection_pseudoLeviCivitaConnection I (M := M)
  have hRicciAlong (v : TangentBundle I M) (hv : v.2 ∈ (cones).cone v.proj)
      (hDom : (Dg).geodesicDomain v = univ) (t : ℝ) :
      let γ := (Dg).maximalGeodesic v
      0 ≤ (Dg).ricci (γ t) (velocity I γ t).2 (velocity I γ t).2 := by
    let γ := (Dg).maximalGeodesic v
    have hNontriv : ((Dg).geodesicDomain v).Nontrivial := by
      rw [hDom]
      exact ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩
    obtain ⟨hLine, hVelocity⟩ := (Dg).isGeodesicOn_maximalGeodesic v hNontriv
    rw [hDom] at hLine hVelocity
    have hInitial : (velocityWithin I γ univ 0).2 ∈ (cones).cone (γ 0) :=
      (congrArg (fun z : TangentBundle I M ↦ z.2 ∈ (cones).cone z.proj) hVelocity).mpr hv
    letI : ContMDiffCovariantDerivative Dg 0 := (Dg).contMDiffCovariantDerivative_zero_of_one
    have hFuture : (velocity I γ t).2 ∈ (cones).cone (γ t) := by
      have hvAt := hLine.isParallelOn_velocityWithin.mem_cone hcov.isPseudoMetricCompatible ordConnected_univ
        (hLine.contMDiffOn_one uniqueDiffOn_univ) (mem_univ 0) (mem_univ t) hInitial
      change (velocityWithin I γ univ t).2 ∈ (cones).cone (γ t) at hvAt
      have he := congrFun (velocityWithin_univ (I := I) γ) t
      exact (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ (cones).cone w.proj) he).mp hvAt
    obtain ⟨_, -, ht⟩ := o.mem_coneStructure_cone.mp hFuture
    exact hRicci _ _ ht.1
  obtain ⟨v, -, hv, hIncomplete⟩ :=
    hawking_penrose_incomplete_over_compact_bottleneck hcov hGH hBottleneck
      (fun v _ hv hc ↦ hRicciAlong v hv hc) (fun v _ hv hc ↦ hGeneric v hv hc)
  exact hNo ⟨v, hv, hIncomplete⟩

/-- A closed future trapped surface yields causal geodesic incompleteness
in the globally hyperbolic, chart-local setting, under causal convergence
and intrinsic transverse genericity. -/
theorem hawking_penrose_incomplete_of_charted_trapped_horismos
    (hGH : (cones).IsGloballyHyperbolic)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
    {ι : N → M} (hTrapped : o.IsClosedFutureTrappedSurface J ι)
    (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (hChart : (cones).horismosFuture (range ι) ⊆ e.baseSet)
    (hRicci : ∀ x (k : TangentSpace I x), IsCausal k → 0 ≤ (Dg).ricci x k k)
    (hGeneric : ∀ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj →
      (Dg).geodesicDomain v = univ →
      ∃ t, let γ := (Dg).maximalGeodesic v
           screenCurvature (isPseudoMetricCompatible_pseudoLeviCivitaConnection I)
             (γ t) (velocity I γ t).2 ≠ 0) :
    ∃ v : TangentBundle I M, v.2 ∈ (cones).cone v.proj ∧ (Dg).geodesicDomain v ≠ univ := by
  exact hawking_penrose_incomplete_of_trapped_surface_globally_hyperbolic
    o hGH hTrapped hRicci hGeneric

end Coelestis.GeneralRelativity
