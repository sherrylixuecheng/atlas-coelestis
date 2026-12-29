import Coelestis.GeneralRelativity.HawkingPenroseCompactLevel
import Coelestis.GeneralRelativity.HawkingPenroseWindowLimit
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.AvezSeifert
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.MaximizingCorner
import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.CausalPlain

/-!
# GR-14 · Actual compact initial data and finite maximizing windows

On a compact bottleneck covered by one tangent-bundle trivialization, use
unit chart norm to fix the affine scale of future causal velocities. The
possible centered velocities form a compact subset of the tangent bundle.
In a boundaryless globally hyperbolic spacetime, Avez–Seifert gives
maximizing geodesics for the endpoint pairs. After centering at a crossing
and changing the affine scale, their initial velocities belong to the
same compact subset, and every contained closed subwindow maximizes.

Under the additional contradiction premise that all normalized data
generate complete geodesics, continuity of the exponential map on its
domain makes the image of every bounded affine window compact. The
escaping endpoints then force maximizing intervals to grow without
bound in both affine directions. Constant affine speed and continuity of
the time separation give a single complete limiting geodesic maximizing
on all symmetric integer windows.

The bottleneck and the escaping endpoint pairs are taken as inputs. A
convergent subsequence of bottleneck crossings supplies a single local
chart for the selected segments, even if the whole bottleneck does not
lie in any one chart. The causal hypotheses of the general
Hawking–Penrose theorem are weaker than global hyperbolicity.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Bundle Filter Set MeasureTheory PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Manifold Topology ContDiff ENNReal

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 3 M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 1 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)
  (e : Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
  {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
  [ContMDiffCovariantDerivative cov 1]

/-- Future causal vectors with unit norm in a chosen bundle chart,
based in the bottleneck. -/
def hawkingPenroseUnitInitialData (K : Set M) : Set (TangentBundle I M) :=
  {v | v.proj ∈ K ∧ ‖(e v).2‖ = 1 ∧ v.2 ∈ o.coneStructure.cone v.proj}

/-- The initial data are compact over a compact bottleneck covered by
the chosen bundle chart. -/
theorem hawking_penrose_isCompact_unit_initial_data {K : Set M}
    (hK : IsCompact K) (hChart : K ⊆ e.baseSet) :
    IsCompact (hawkingPenroseUnitInitialData o e K) := by
  letI : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    .of_le (n := 1) zero_le_one
  let lift (z : M × E) : TangentBundle I M := ⟨z.1, e.symm z.1 z.2⟩
  let unit : Set (M × E) := K ×ˢ Metric.sphere (0 : E) 1
  let closedCone : Set (TangentBundle I M) := o.coneStructure.totalSet ∪ {z | z.2 = 0}
  have hUnit : IsCompact unit := hK.prod (isCompact_sphere (0 : E) 1)
  have hImage := hUnit.image_of_continuousOn
    (e.continuousOn_symm.mono fun z hz ↦ ⟨hChart hz.1, mem_univ z.2⟩ :
      ContinuousOn lift unit)
  have heq : hawkingPenroseUnitInitialData o e K = lift '' unit ∩ closedCone := by
    ext v
    constructor
    · rintro ⟨hBase, hNorm, hCausal⟩
      exact ⟨⟨(v.proj, (e v).2), ⟨hBase, mem_sphere_zero_iff_norm.mpr hNorm⟩,
        TotalSpace.mk_inj.mpr (e.symm_proj_apply v (hChart hBase))⟩, Or.inl hCausal⟩
    · rintro ⟨⟨z, hz, rfl⟩, hCone⟩
      have hBase : z.1 ∈ e.baseSet := hChart hz.1
      have hNorm : ‖(e (lift z)).2‖ = 1 := by
        simp only [lift, e.apply_mk_symm hBase]
        exact mem_sphere_zero_iff_norm.mp hz.2
      refine ⟨hz.1, hNorm, hCone.resolve_right fun hZero ↦ ?_⟩
      have hZero' : e.symm z.1 z.2 = 0 := hZero
      dsimp only [lift] at hNorm
      rw [hZero', ← e.continuousLinearMapAt_apply_of_mem ℝ hBase, map_zero, norm_zero] at hNorm
      exact zero_ne_one hNorm
  rw [heq]
  exact hImage.inter_right o.isClosedConeBundle_coneStructure

private theorem normalize_maximizing_segment_at_crossing
    (hcov : cov.IsPseudoLeviCivitaConnection)
    {K : Set M} (hChart : K ⊆ e.baseSet)
    {p q : M} {δ : ℝ → M} (hGeo : cov.IsGeodesicOn δ (Icc 0 1))
    (hCausal : o.coneStructure.IsCausalCurveOn δ (Icc 0 1))
    (hStart : δ 0 = p) (hEnd : δ 1 = q)
    (hMax : ENNReal.ofReal (lorentzianLength I δ 0 1) = o.timeSeparation p q)
    (s : unitInterval) (hs : δ (s : ℝ) ∈ K) (hs₀ : 0 < (s : ℝ)) (hs₁ : (s : ℝ) < 1) :
    ∃ (v : TangentBundle I M) (a b : ℝ),
      cov.maximalGeodesic v a = p ∧ cov.maximalGeodesic v b = q ∧
      v ∈ hawkingPenroseUnitInitialData o e K ∧ a < 0 ∧ 0 < b ∧
      Icc a b ⊆ cov.geodesicDomain v ∧
      o.coneStructure.IsCausalCurveOn (cov.maximalGeodesic v) (Icc a b) ∧
      ∀ s t, a ≤ s → s ≤ t → t ≤ b →
        ENNReal.ofReal (lorentzianLength I (cov.maximalGeodesic v) s t) =
          o.timeSeparation (cov.maximalGeodesic v s) (cov.maximalGeodesic v t) := by
  letI : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  let w := velocityWithin I δ (Icc 0 1) (s : ℝ)
  have hw : w.2 ∈ o.coneStructure.cone w.proj :=
    hGeo.velocityWithin_mem_cone hcov.isPseudoMetricCompatible hCausal zero_lt_one s.2
  have hBase : w.proj ∈ e.baseSet := hChart hs
  let r := ‖(e w).2‖
  have hr : 0 < r := norm_pos_iff.mpr fun he ↦ by
    have hBack := e.symm_proj_apply w hBase
    rw [he, ← e.symmL_apply (R := ℝ) hBase, map_zero] at hBack
    exact o.coneStructure.blunt _ (hBack.symm ▸ hw)
  let k := r⁻¹
  have hk : 0 < k := inv_pos.mpr hr
  let v : TangentBundle I M := ⟨w.proj, k • w.2⟩
  have hUnit : v ∈ hawkingPenroseUnitInitialData o e K := by
    refine ⟨hs, ?_, (o.coneStructure.cone w.proj).smul_mem hk hw⟩
    change ‖(e (⟨w.proj, k • w.2⟩ : TangentBundle I M)).2‖ = 1
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hBase,
      map_smul, e.continuousLinearMapAt_apply_of_mem ℝ hBase,
      norm_smul, Real.norm_of_nonneg hk.le]
    exact inv_mul_cancel₀ hr.ne'
  let a : ℝ := -(s : ℝ) / k
  let b : ℝ := (1 - (s : ℝ)) / k
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hs₀) hk
  have hb : 0 < b := div_pos (sub_pos.mpr hs₁) hk
  have hZero : (0 : ℝ) ∈ Icc a b := ⟨ha.le, hb.le⟩
  have hAffStart : k * a + (s : ℝ) = 0 := by
    dsimp only [a]
    rw [mul_comm k, div_mul_cancel₀ _ hk.ne', neg_add_cancel]
  have hAffEnd : k * b + (s : ℝ) = 1 := by
    dsimp only [b]
    rw [mul_comm k, div_mul_cancel₀ _ hk.ne', sub_add_cancel]
  have hPre : (fun t ↦ k * t + (s : ℝ)) ⁻¹' Icc 0 1 = Icc a b := by
    rw [preimage_mul_add_Icc hk, zero_sub]
  let γ (t : ℝ) := δ (k * t + (s : ℝ))
  have hγGeo : cov.IsGeodesicOn γ (Icc a b) := by
    simpa only [hPre] using hGeo.comp_mul_add k (s : ℝ)
  have hγCausal : o.coneStructure.IsCausalCurveOn γ (Icc a b) := by
    simpa only [hPre] using hCausal.comp_mul_add_of_pos hk (s : ℝ)
  have hVelocity : velocityWithin I γ (Icc a b) 0 = v := by
    have hPreZero : 0 ∈ (fun t ↦ k * t + (s : ℝ)) ⁻¹' Icc 0 1 := hPre.symm ▸ hZero
    have hComp := hGeo.velocityWithin_comp_mul_add k (s : ℝ) hPreZero
    rw [hPre] at hComp
    have hRight : (⟨δ (k * 0 + (s : ℝ)), k • (velocityWithin I δ (Icc 0 1)
        (k * 0 + (s : ℝ))).2⟩ : TangentBundle I M) = v := by
      rw [show k * 0 + (s : ℝ) = s by simp]
      rfl
    exact hComp.trans hRight
  have hDomain := hγGeo.subset_geodesicDomain (convex_Icc a b).isPreconnected hZero
  have hAgree := hγGeo.eqOn_maximalGeodesic (convex_Icc a b).isPreconnected hZero
  rw [hVelocity] at hDomain hAgree
  have hγStart : γ a = p := by simpa only [γ, hAffStart] using hStart
  have hγEnd : γ b = q := by simpa only [γ, hAffEnd] using hEnd
  have hγLength : lorentzianLength I γ a b = lorentzianLength I δ 0 1 := by
    have hDiff := hCausal.ae_velocity_mem.mono fun _ ht ↦ ht.1
    have hDiff' : ∀ᵐ t ∂MeasureTheory.volume.restrict (Icc (k * a + (s : ℝ)) (k * b + (s : ℝ))),
        MDifferentiableAt 𝓘(ℝ) I δ t := by rwa [hAffStart, hAffEnd]
    have h := lorentzianLength_comp_mul_add (γ := δ) hk (ha.le.trans hb.le) hDiff'
    simpa only [hAffStart, hAffEnd] using h
  have hγMax : ENNReal.ofReal (lorentzianLength I γ a b) = o.timeSeparation (γ a) (γ b) := by
    rw [hγLength, hγStart, hγEnd, hMax]
  have hab := ha.le.trans hb.le
  refine ⟨v, a, b, (hAgree (left_mem_Icc.mpr hab)).symm.trans hγStart,
    (hAgree (right_mem_Icc.mpr hab)).symm.trans hγEnd,
    hUnit, ha, hb, hDomain, hγCausal.congr hAgree, fun u t hau hut htb ↦ ?_⟩
  have hSmall := o.lorentzianLength_eq_timeSeparation_of_subset hγCausal hγMax hau hut htb
  rw [lorentzianLength_congr hut (hAgree.mono (Icc_subset_Icc hau htb)),
    hAgree ⟨hau, hut.trans htb⟩, hAgree ⟨hau.trans hut, htb⟩] at hSmall
  exact hSmall

private theorem centered_maximizing_segment
    [BoundarylessManifold I M] (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hChart : K ⊆ e.baseSet)
    {p q : M} (hpq : o.coneStructure.ChronoLT p q) (hp : p ∉ K) (hq : q ∉ K)
    (hCrosses : ∀ path : Path p q, ∃ t, path t ∈ K) :
    ∃ (v : TangentBundle I M) (a b : ℝ),
      cov.maximalGeodesic v a = p ∧ cov.maximalGeodesic v b = q ∧
      v ∈ hawkingPenroseUnitInitialData o e K ∧ a < 0 ∧ 0 < b ∧
      Icc a b ⊆ cov.geodesicDomain v ∧
      o.coneStructure.IsCausalCurveOn (cov.maximalGeodesic v) (Icc a b) ∧
      ∀ s t, a ≤ s → s ≤ t → t ≤ b →
        ENNReal.ofReal (lorentzianLength I (cov.maximalGeodesic v) s t) =
          o.timeSeparation (cov.maximalGeodesic v s) (cov.maximalGeodesic v t) := by
  obtain ⟨δ, hGeo, hCausal, hStart, hEnd, hMax⟩ :=
    hcov.exists_isGeodesicOn_timeSeparation hGH hpq.causalPrec
  let path : Path p q :=
    ⟨⟨fun t ↦ δ t, continuousOn_iff_continuous_domRestrict.mp hCausal.continuousOn⟩, hStart, hEnd⟩
  obtain ⟨s, hs⟩ := hCrosses path
  change δ (s : ℝ) ∈ K at hs
  have hs₀ : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 fun he ↦ by
    rw [← he, hStart] at hs
    exact hp hs
  have hs₁ : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun he ↦ by
    rw [he, hEnd] at hs
    exact hq hs
  exact normalize_maximizing_segment_at_crossing o e hcov hChart hGeo hCausal
    hStart hEnd hMax s hs hs₀ hs₁

/-- Geodesics for escaping pairs can be affinely centered and normalized
at their bottleneck crossings. Every subwindow of each segment maximizes. -/
theorem hawking_penrose_exists_centered_maximizing_segments
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hChart : K ⊆ e.baseSet)
    (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K) :
    ∃ (v : ℕ → TangentBundle I M) (a b : ℕ → ℝ),
      (∀ L : Set M, IsCompact L → ∀ᶠ n in atTop,
        cov.maximalGeodesic (v n) (a n) ∉ L ∧ cov.maximalGeodesic (v n) (b n) ∉ L) ∧
      ∀ᶠ n in atTop, v n ∈ hawkingPenroseUnitInitialData o e K ∧ a n < 0 ∧ 0 < b n ∧
        Icc (a n) (b n) ⊆ cov.geodesicDomain (v n) ∧
        o.coneStructure.IsCausalCurveOn (cov.maximalGeodesic (v n)) (Icc (a n) (b n)) ∧
        ∀ s t, a n ≤ s → s ≤ t → t ≤ b n →
          ENNReal.ofReal (lorentzianLength I (cov.maximalGeodesic (v n)) s t) =
            o.timeSeparation (cov.maximalGeodesic (v n) s) (cov.maximalGeodesic (v n) t) := by
  classical
  obtain ⟨hK, p, q, hOrdered, hEscape, -, hPath⟩ := hBottleneck
  have hFamily (n : ℕ) : ∃ (v : TangentBundle I M) (a b : ℝ),
      p n ∉ K → q n ∉ K →
        cov.maximalGeodesic v a = p n ∧ cov.maximalGeodesic v b = q n ∧
        v ∈ hawkingPenroseUnitInitialData o e K ∧ a < 0 ∧ 0 < b ∧
        Icc a b ⊆ cov.geodesicDomain v ∧
        o.coneStructure.IsCausalCurveOn (cov.maximalGeodesic v) (Icc a b) ∧
        ∀ s t, a ≤ s → s ≤ t → t ≤ b →
          ENNReal.ofReal (lorentzianLength I (cov.maximalGeodesic v) s t) =
            o.timeSeparation (cov.maximalGeodesic v s) (cov.maximalGeodesic v t) := by
    by_cases hn : p n ∉ K ∧ q n ∉ K
    · obtain ⟨v, a, b, h⟩ :=
        centered_maximizing_segment o e hcov hGH hChart (hOrdered n) hn.1 hn.2 (hPath n)
      exact ⟨v, a, b, fun _ _ ↦ h⟩
    · exact ⟨⟨p n, 0⟩, 0, 0, fun hp hq ↦ (hn ⟨hp, hq⟩).elim⟩
  choose v a b hSegment using hFamily
  have hOutside := hEscape K hK
  refine ⟨v, a, b, fun L hL ↦ ?_, ?_⟩
  · filter_upwards [hOutside, hEscape L hL] with n hn hnl
    obtain ⟨hP, hQ, -⟩ := hSegment n hn.1 hn.2
    simpa only [hP, hQ] using hnl
  · exact hOutside.mono fun n hn ↦ (hSegment n hn.1 hn.2).2.2

private theorem normalized_maximal_geodesic_continuousOn
    {K : Set M} (hChart : K ⊆ e.baseSet)
    (hComplete : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ) :
    ContinuousOn (fun z : TangentBundle I M × ℝ ↦ cov.maximalGeodesic z.1 z.2)
      (hawkingPenroseUnitInitialData o e K ×ˢ (univ : Set ℝ)) := by
  let D := hawkingPenroseUnitInitialData o e K
  let S := D ×ˢ (univ : Set ℝ)
  let scaled (z : TangentBundle I M × ℝ) : TangentBundle I M :=
    ⟨z.1.proj, z.2 • z.1.2⟩
  let coord (z : TangentBundle I M × ℝ) : M × E := (z.1.proj, z.2 • (e z.1).2)
  let eval (z : TangentBundle I M × ℝ) : M := cov.maximalGeodesic z.1 z.2
  have hCoord : ContinuousOn coord S := by
    have hVec : ContinuousOn (fun z : TangentBundle I M × ℝ ↦ (e z.1).2) S :=
      continuous_snd.comp_continuousOn (e.continuousOn.comp continuous_fst.continuousOn
        (fun z hz ↦ e.mem_source.mpr (hChart hz.1.1)))
    exact ((FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_fst).continuousOn.prodMk
      (continuous_snd.continuousOn.smul hVec)
  have hScaled : ContinuousOn scaled S := by
    refine (e.continuousOn_symm.comp hCoord
      (fun z hz ↦ ⟨hChart hz.1.1, mem_univ _⟩)).congr fun z hz ↦ ?_
    have hBase : z.1.proj ∈ e.baseSet := hChart hz.1.1
    have hFiber : e.symm z.1.proj (z.2 • (e z.1).2) = z.2 • z.1.2 := by
      rw [← e.symmL_apply (R := ℝ) hBase, map_smul, e.symmL_apply (R := ℝ) hBase,
        e.symm_proj_apply z.1 hBase]
    exact (TotalSpace.mk_inj.mpr hFiber).symm
  have hExp (z : TangentBundle I M × ℝ) (hz : z ∈ S) :=
    cov.maximalGeodesic_eq_expAt (v := z.1) (t := z.2)
      (by rw [hComplete z.1 hz.1]; exact mem_univ _)
  show ContinuousOn eval S
  exact
    (cov.continuousOn_exp.comp hScaled (fun z hz ↦ (hExp z hz).1)).congr
      fun z hz ↦ (hExp z hz).2

/-- If all compact normalized initial data generate complete geodesics,
escaping endpoints of centered segments escape in affine parameter as well. -/
theorem hawking_penrose_affine_endpoints_escape_of_complete
    {K : Set M} (hK : IsCompact K) (hChart : K ⊆ e.baseSet)
    (hComplete : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ)
    (v : ℕ → TangentBundle I M) (a b : ℕ → ℝ)
    (hData : ∀ᶠ n in atTop, v n ∈ hawkingPenroseUnitInitialData o e K ∧ a n ≤ 0 ∧ 0 ≤ b n)
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop,
      cov.maximalGeodesic (v n) (a n) ∉ L ∧ cov.maximalGeodesic (v n) (b n) ∉ L) :
    ∀ R : ℝ, 0 ≤ R → ∀ᶠ n in atTop, a n < -R ∧ R < b n := by
  intro R hR
  let D := hawkingPenroseUnitInitialData o e K
  let S := D ×ˢ Icc (-R) R
  let eval (z : TangentBundle I M × ℝ) : M := cov.maximalGeodesic z.1 z.2
  have hS : IsCompact S := (hawking_penrose_isCompact_unit_initial_data o e hK hChart).prod isCompact_Icc
  have hEval : ContinuousOn eval S :=
    (normalized_maximal_geodesic_continuousOn o e hChart hComplete).mono (prod_mono_right (subset_univ _))
  have hImage := hS.image_of_continuousOn hEval
  filter_upwards [hData, hEscape (eval '' S) hImage] with n hn hOut
  exact ⟨lt_of_not_ge fun hLeft ↦ hOut.1 ⟨(v n, a n),
      ⟨hn.1, hLeft, hn.2.1.trans hR⟩, rfl⟩,
    lt_of_not_ge fun hRight ↦ hOut.2 ⟨(v n, b n),
      ⟨hn.1, (neg_nonpos.mpr hR).trans hn.2.2, hRight⟩, rfl⟩⟩

private theorem maximizing_windows_from_centered_segments
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hChart : K ⊆ e.baseSet) (hK : IsCompact K)
    (hComplete : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ)
    (v : ℕ → TangentBundle I M) (a b : ℕ → ℝ)
    (hEscape : ∀ L : Set M, IsCompact L → ∀ᶠ n in atTop,
      cov.maximalGeodesic (v n) (a n) ∉ L ∧ cov.maximalGeodesic (v n) (b n) ∉ L)
    (hSegments : ∀ᶠ n in atTop, v n ∈ hawkingPenroseUnitInitialData o e K ∧ a n < 0 ∧ 0 < b n ∧
      ∀ s t, a n ≤ s → s ≤ t → t ≤ b n →
        ENNReal.ofReal (lorentzianLength I (cov.maximalGeodesic (v n)) s t) =
          o.timeSeparation (cov.maximalGeodesic (v n) s) (cov.maximalGeodesic (v n) t)) :
    ∃ v ∈ hawkingPenroseUnitInitialData o e K,
      cov.IsGeodesicOn (cov.maximalGeodesic v) univ ∧
      (∀ t, (velocity I (cov.maximalGeodesic v) t).2 ∈
        o.coneStructure.cone (cov.maximalGeodesic v t)) ∧
      ∀ n : ℕ,
        ENNReal.ofReal
            (lorentzianLength I (cov.maximalGeodesic v) (-(n + 1 : ℝ)) (n + 1 : ℝ)) =
          o.timeSeparation (cov.maximalGeodesic v (-(n + 1 : ℝ)))
            (cov.maximalGeodesic v (n + 1 : ℝ)) := by
  letI : IsContMDiffPseudoRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    .of_le (n := 1) zero_le_one
  let D := hawkingPenroseUnitInitialData o e K
  letI : CompactSpace D :=
    isCompact_iff_compactSpace.mp
      (hawking_penrose_isCompact_unit_initial_data o e hK hChart)
  let γ (v : D) := cov.maximalGeodesic v.val
  let R (n : ℕ) : ℝ := n + 1
  let ell (n : ℕ) (v : D) := ENNReal.ofReal (lorentzianLength I (γ v) (-(R n)) (R n))
  let sep (n : ℕ) (v : D) := o.timeSeparation (γ v (-(R n))) (γ v (R n))
  have hR (n : ℕ) : 0 < R n := by dsimp only [R]; positivity
  have hEval (t : ℝ) : Continuous (fun v : D ↦ γ v t) := by
    have hOn : ContinuousOn (fun v : TangentBundle I M ↦ cov.maximalGeodesic v t) D :=
      (normalized_maximal_geodesic_continuousOn o e hChart hComplete).comp
        (continuous_id.prodMk continuous_const).continuousOn (fun v hv ↦ ⟨hv, mem_univ _⟩)
    exact hOn.domRestrict
  have hSep (n : ℕ) : Continuous (sep n) :=
    (o.continuous_timeSeparation hGH o.isCausallyPlain_coneStructure).comp
      ((hEval (-(R n))).prodMk (hEval (R n)))
  have hLineData (v : D) :
      cov.IsGeodesicOn (γ v) univ ∧ velocityWithin I (γ v) univ 0 = v.val := by
    have hDomain := hComplete v.val v.property
    have hNontrivial : (cov.geodesicDomain v.val).Nontrivial := by
      rw [hDomain]
      exact ⟨0, mem_univ 0, 1, mem_univ 1, zero_ne_one⟩
    obtain ⟨hLine, hVelocity⟩ := cov.isGeodesicOn_maximalGeodesic v.val hNontrivial
    rw [hDomain] at hLine hVelocity
    exact ⟨hLine, hVelocity⟩
  have hLengthFormula (n : ℕ) (v : D) :
      ell n v = ENNReal.ofReal ((R n - -(R n)) * √(pseudoInner ℝ v.val.2 v.val.2)) := by
    obtain ⟨hLine, hVelocity⟩ := hLineData v
    have hOrder : -(R n) < R n := (neg_neg_of_pos (hR n)).trans (hR n)
    have hInitial : (0 : ℝ) ∈ Icc (-(R n)) (R n) := ⟨neg_nonpos.mpr (hR n).le, (hR n).le⟩
    have hLineOn := hLine.mono (subset_univ _) (uniqueDiffOn_Icc hOrder)
    have hVelocityWithin := (velocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hOrder 0 hInitial)
      (hLine.mdifferentiableWithinAt (mem_univ 0))).trans hVelocity
    unfold ell γ
    rw [hLineOn.lorentzianLength_eq_mul_of_mem hcov.isPseudoMetricCompatible le_rfl hOrder.le
      le_rfl hInitial, hVelocityWithin]
  have hLength (n : ℕ) : Continuous (ell n) := by
    rw [show ell n = _ from funext (hLengthFormula n)]
    exact ENNReal.continuous_ofReal.comp (continuous_const.mul
      (continuous_pseudoInner_self_tangentBundle.comp continuous_subtype_val).sqrt)
  let scale : ℝ≥0∞ → ℝ := fun x ↦ (ENNReal.orderIsoUnitIntervalBirational x : ℝ)
  have hScale : StrictMono scale := fun _ _ h ↦ ENNReal.orderIsoUnitIntervalBirational.strictMono h
  have hScaleContinuous : Continuous scale :=
    continuous_subtype_val.comp ENNReal.orderIsoUnitIntervalBirational.continuous
  let loss (n : ℕ) (v : D) := scale (sep n v) - scale (ell n v)
  have hLoss (n : ℕ) : Continuous (loss n) :=
    (hScaleContinuous.comp (hSep n)).sub (hScaleContinuous.comp (hLength n))
  have hData : ∀ᶠ n in atTop, v n ∈ D ∧ a n ≤ 0 ∧ 0 ≤ b n :=
    hSegments.mono fun _ hn ↦ ⟨hn.1, hn.2.1.le, hn.2.2.1.le⟩
  have hAffine := hawking_penrose_affine_endpoints_escape_of_complete o e hK hChart
    hComplete v a b hData hEscape
  have hFinite (n : ℕ) : ∃ z ∈ (univ : Set D), ∀ j ≤ n, loss j z = 0 := by
    obtain ⟨k, hSegment, hPast, hFuture⟩ := (hSegments.and (hAffine (R n) (hR n).le)).exists
    obtain ⟨hv, -, -, hMax⟩ := hSegment
    refine ⟨⟨v k, hv⟩, mem_univ _, fun j hj ↦ ?_⟩
    have hRadius : R j ≤ R n := add_le_add_left (Nat.cast_le.mpr hj) _
    have hEquality := hMax (-(R j)) (R j) (hPast.le.trans (neg_le_neg hRadius))
      ((neg_nonpos.mpr (hR j).le).trans (hR j).le) (hRadius.trans hFuture.le)
    exact sub_eq_zero.mpr (congrArg scale hEquality.symm)
  obtain ⟨z, -, hZero⟩ := hawking_penrose_maximizing_window_limit
    (isCompact_univ : IsCompact (univ : Set D)) loss hLoss hFinite
  obtain ⟨hLine, hVelocity⟩ := hLineData z
  refine ⟨z.val, z.property, hLine, fun t ↦ ?_,
    fun n ↦ (hScale.injective (sub_eq_zero.mp (hZero n))).symm⟩
  letI : ContMDiffCovariantDerivative cov 0 := cov.contMDiffCovariantDerivative_zero_of_one
  have hInitial : (velocityWithin I (γ z) univ 0).2 ∈ o.coneStructure.cone (γ z 0) :=
    (congrArg (fun w : TangentBundle I M ↦ w.2 ∈ o.coneStructure.cone w.proj) hVelocity).mpr
      z.property.2.2
  change (velocity I (γ z) t).2 ∈ o.coneStructure.cone (γ z t)
  rw [← velocityWithin_univ]
  exact hLine.isParallelOn_velocityWithin.mem_cone
    hcov.isPseudoMetricCompatible ordConnected_univ (hLine.contMDiffOn_one uniqueDiffOn_univ)
    (mem_univ 0) (mem_univ t) hInitial

/-- If the chart-normalized data are complete, an actual maximal geodesic
through the bottleneck maximizes between the endpoints of every symmetric
integer window. Both proper-time and separation continuity are derived. -/
theorem hawking_penrose_exists_maximizing_windows_of_complete
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hChart : K ⊆ e.baseSet)
    (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K)
    (hComplete : ∀ v ∈ hawkingPenroseUnitInitialData o e K, cov.geodesicDomain v = univ) :
    ∃ v ∈ hawkingPenroseUnitInitialData o e K,
      cov.IsGeodesicOn (cov.maximalGeodesic v) univ ∧
      (∀ t, (velocity I (cov.maximalGeodesic v) t).2 ∈
        o.coneStructure.cone (cov.maximalGeodesic v t)) ∧
      ∀ n : ℕ,
        ENNReal.ofReal
            (lorentzianLength I (cov.maximalGeodesic v) (-(n + 1 : ℝ)) (n + 1 : ℝ)) =
          o.timeSeparation (cov.maximalGeodesic v (-(n + 1 : ℝ)))
            (cov.maximalGeodesic v (n + 1 : ℝ)) := by
  obtain ⟨v, a, b, hEscape, hSegments⟩ :=
    hawking_penrose_exists_centered_maximizing_segments o e hcov hGH hChart hBottleneck
  exact maximizing_windows_from_centered_segments o e hcov hGH hChart hBottleneck.1 hComplete
    v a b hEscape (hSegments.mono fun _ h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩)

/-- Compactness of the entire bottleneck selects a subsequence of crossings
inside one local chart. Completeness on causal data over the original
bottleneck gives a maximizing geodesic without a global chart hypothesis. -/
theorem hawking_penrose_exists_maximizing_windows_over_compact_bottleneck
    [BoundarylessManifold I M]
    (hcov : cov.IsPseudoLeviCivitaConnection)
    (hGH : o.coneStructure.IsGloballyHyperbolic)
    {K : Set M} (hBottleneck : CompactTimeBottleneck o.coneStructure.ChronoLT K)
    (hComplete : ∀ v : TangentBundle I M, v.proj ∈ K →
      v.2 ∈ o.coneStructure.cone v.proj → cov.geodesicDomain v = univ) :
    ∃ v : TangentBundle I M, v.proj ∈ K ∧ v.2 ∈ o.coneStructure.cone v.proj ∧
      cov.IsGeodesicOn (cov.maximalGeodesic v) univ ∧
      (∀ t, (velocity I (cov.maximalGeodesic v) t).2 ∈
        o.coneStructure.cone (cov.maximalGeodesic v t)) ∧
      ∀ n : ℕ,
        ENNReal.ofReal
            (lorentzianLength I (cov.maximalGeodesic v) (-(n + 1 : ℝ)) (n + 1 : ℝ)) =
          o.timeSeparation (cov.maximalGeodesic v (-(n + 1 : ℝ)))
            (cov.maximalGeodesic v (n + 1 : ℝ)) := by
  classical
  letI : FirstCountableTopology M := I.firstCountableTopology M
  obtain ⟨hK, p, q, hOrdered, hEscape, -, hCrosses⟩ := hBottleneck
  choose δ hGeo hCausal hLeft hRight hMax using fun n ↦
    hcov.exists_isGeodesicOn_timeSeparation hGH (hOrdered n).causalPrec
  let path (n : ℕ) : Path (p n) (q n) :=
    ⟨⟨fun t ↦ δ n t, continuousOn_iff_continuous_domRestrict.mp (hCausal n).continuousOn⟩,
      hLeft n, hRight n⟩
  choose s hs using fun n ↦ hCrosses n (path n)
  let cross (n : ℕ) : M := δ n (s n : ℝ)
  have hCrossInK (n : ℕ) : cross n ∈ K := hs n
  obtain ⟨x, hx, φ, hMono, hLimit⟩ := hK.isSeqCompact hCrossInK
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  letI : MemTrivializationAtlas e := by dsimp only [e]; infer_instance
  have hxBase : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E _ x
  have hBaseEventually : ∀ᶠ n in atTop, cross (φ n) ∈ e.baseSet :=
    hLimit.eventually (e.open_baseSet.mem_nhds hxBase)
  obtain ⟨N, hTail⟩ := eventually_atTop.1
    (hBaseEventually.and (hMono.tendsto_atTop.eventually (hEscape K hK)))
  let shift (n : ℕ) := n + N
  let ψ := φ ∘ shift
  have hShift : Tendsto shift atTop atTop := tendsto_atTop.2 fun b ↦
    (eventually_ge_atTop b).mono fun n hn ↦ hn.trans (by dsimp only [shift]; omega)
  have hCofinal : Tendsto ψ atTop atTop := hMono.tendsto_atTop.comp hShift
  have hShiftBound (n : ℕ) : N ≤ shift n := by dsimp only [shift]; omega
  let W := insert x (range (cross ∘ ψ))
  have hW : IsCompact W := (hLimit.comp hShift).isCompact_insert_range
  have hWSubset : W ⊆ K := by
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact hx
    · exact hCrossInK (ψ n)
  have hChart : W ⊆ e.baseSet := by
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact hxBase
    · exact (hTail _ (hShiftBound n)).1
  have hLocalComplete (v : TangentBundle I M) (hv : v ∈ hawkingPenroseUnitInitialData o e W) :
      cov.geodesicDomain v = univ := hComplete v (hWSubset hv.1) hv.2.2
  have hLocalSegments (n : ℕ) : ∃ (v : TangentBundle I M) (a b : ℝ),
      cov.maximalGeodesic v a = p (ψ n) ∧ cov.maximalGeodesic v b = q (ψ n) ∧
      v ∈ hawkingPenroseUnitInitialData o e W ∧ a < 0 ∧ 0 < b ∧
      Icc a b ⊆ cov.geodesicDomain v ∧
      o.coneStructure.IsCausalCurveOn (cov.maximalGeodesic v) (Icc a b) ∧
      ∀ u t, a ≤ u → u ≤ t → t ≤ b →
        ENNReal.ofReal (lorentzianLength I (cov.maximalGeodesic v) u t) =
          o.timeSeparation (cov.maximalGeodesic v u) (cov.maximalGeodesic v t) := by
    have hEnds := (hTail _ (hShiftBound n)).2
    have h₀ : 0 < (s (ψ n) : ℝ) := lt_of_le_of_ne (s (ψ n)).2.1 fun he ↦ hEnds.1 (by
      have hAt := hCrossInK (ψ n)
      change δ (ψ n) (s (ψ n) : ℝ) ∈ K at hAt
      rwa [← he, hLeft (ψ n)] at hAt)
    have h₁ : (s (ψ n) : ℝ) < 1 := lt_of_le_of_ne (s (ψ n)).2.2 fun he ↦ hEnds.2 (by
      have hAt := hCrossInK (ψ n)
      change δ (ψ n) (s (ψ n) : ℝ) ∈ K at hAt
      rwa [he, hRight (ψ n)] at hAt)
    exact normalize_maximizing_segment_at_crossing o e hcov hChart (hGeo (ψ n))
      (hCausal (ψ n)) (hLeft (ψ n)) (hRight (ψ n)) (hMax (ψ n)) (s (ψ n))
      (mem_insert_of_mem _ (mem_range_self n)) h₀ h₁
  choose v a b left right hSegments using hLocalSegments
  have hEscape' (L : Set M) (hL : IsCompact L) : ∀ᶠ n in atTop,
      cov.maximalGeodesic (v n) (a n) ∉ L ∧ cov.maximalGeodesic (v n) (b n) ∉ L := by
    filter_upwards [hCofinal.eventually (hEscape L hL)] with n hn
    simpa only [left, right] using hn
  obtain ⟨w, hw, hLine, hFuture, hMaxWindows⟩ :=
    maximizing_windows_from_centered_segments o e hcov hGH hChart hW hLocalComplete
      v a b hEscape' (Eventually.of_forall fun n ↦
        ⟨(hSegments n).1, (hSegments n).2.1, (hSegments n).2.2.1, (hSegments n).2.2.2.2.2⟩)
  exact ⟨w, hWSubset hw.1, hw.2.2, hLine, hFuture, hMaxWindows⟩

end Coelestis.GeneralRelativity
