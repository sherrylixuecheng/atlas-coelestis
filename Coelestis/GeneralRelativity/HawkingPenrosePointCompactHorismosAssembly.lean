import PseudoRiemannian.ToMathlib.Geometry.Manifold.PseudoRiemannian.NullGenerator

/-!
# GR-14 · Compact point horismos from null reconvergence

The unit future null directions in the tangent fibre are compact.
Chronological exit is open in the direction and propagates forward.
A finite subcover therefore gives a uniform affine bound and the
point horismos is the compact image up to that bound minus the open
chronological future. Single-point null geodesic rigidity supplies
all horismos points in the exponential image.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold Bundle Module
open PseudoRiemannian PseudoInnerProductSpace CovariantDerivative
open scoped Topology Manifold ContDiff

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 3 M] [BoundarylessManifold I M]
  [ContMDiffVectorBundle 2 E (TangentSpace I : M → Type _) I]
  [∀ x : M, PseudoInnerProductSpace ℝ (TangentSpace I x)]
  [IsContMDiffPseudoRiemannianBundle I 2 E (TangentSpace I : M → Type _)]
  [IsLorentzian I M] (o : TimeOrientation I M)

local notation "Dg" => pseudoLeviCivitaConnection I M
local notation "cones" => TimeOrientation.coneStructure o

/-- Unit future null initial directions at one spacetime point. The norm is the
    auxiliary norm on the model space of the tangent fibre. -/
def hawkingPenrosePointNullDirections (p : M) : Set (TangentSpace I p) :=
  {k | @Norm.norm E inferInstance k = 1 ∧ k ∈ (cones).cone p ∧ pseudoInner ℝ k k = 0}

/-- The normalized directions form a compact set in the finite-dimensional tangent fibre. -/
theorem hawking_penrose_isCompact_point_null_directions (p : M) :
    IsCompact (hawkingPenrosePointNullDirections o p) := by
  have he : hawkingPenrosePointNullDirections o p =
      (Metric.sphere (0 : E) 1 ∩ insert 0 ((cones).cone p : Set (TangentSpace I p))) ∩
        {k : TangentSpace I p | pseudoInner ℝ k k = 0} := by
    ext k
    simp only [hawkingPenrosePointNullDirections, mem_setOf_eq, mem_inter_iff,
      Metric.mem_sphere, dist_zero_right, mem_insert_iff]
    have hs : (show E from k) ∈ Metric.sphere (0 : E) 1 ↔ @Norm.norm E inferInstance k = 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨hn, hC, hN⟩
      exact ⟨⟨hs.2 hn, Or.inr hC⟩, hN⟩
    · rintro ⟨⟨hn, hzero | hC⟩, hN⟩
      · have hFalse := hs.1 hn
        simp [hzero] at hFalse
      · exact ⟨hs.1 hn, hC, hN⟩
  rw [he]
  have hSphere : IsCompact (Metric.sphere (0 : E) 1) := isCompact_sphere _ _
  letI : NormedAddCommGroup (TangentSpace I p) := inferInstanceAs (NormedAddCommGroup E)
  letI : NormedSpace ℝ (TangentSpace I p) := inferInstanceAs (NormedSpace ℝ E)
  have hMetric : Continuous (fun k : TangentSpace I p ↦ pseudoInner ℝ k k) :=
    (pseudoInnerSL (𝕜 := ℝ) (E := TangentSpace I p)).continuous.clm_apply continuous_id
  exact (hSphere.inter_right (o.isClosedConeBundle_coneStructure.isClosed_insert_zero_cone p)).inter_right
    (isClosed_eq hMetric continuous_const)

/-- Chronological exit of every initial null direction gives a single finite affine
    bound for the point horismos and expresses it as a closed subset of a compact image. -/
theorem hawking_penrose_isCompact_point_horismos_of_null_exit
    (p : M)
    (hComplete : ∀ k ∈ hawkingPenrosePointNullDirections o p,
      (Dg).geodesicDomain ⟨p, k⟩ = univ)
    (hExit : ∀ k ∈ hawkingPenrosePointNullDirections o p,
      ∃ t : ℝ, 0 < t ∧ (cones).ChronoLT p ((Dg).maximalGeodesic ⟨p, k⟩ t)) :
    IsCompact ((cones).horismosFuture {p}) := by
  classical
  let K : Set E := hawkingPenrosePointNullDirections o p
  letI : CompactSpace K := isCompact_iff_compactSpace.1
    (hawking_penrose_isCompact_point_null_directions o p)
  let G (t : ℝ) (k : K) := (Dg).expAt p (t • (show TangentSpace I p from k.val))
  have hg (k : K) : (cones).IsCausalCurveOn ((Dg).maximalGeodesic ⟨p, (show TangentSpace I p from k.val)⟩)
      univ := by
    rw [← hComplete k.val k.2]
    exact (isPseudoMetricCompatible_pseudoLeviCivitaConnection I).isCausalCurveOn_maximalGeodesic
      k.2.2.1
  have hDom (t : ℝ) (k : K) : t ∈ (Dg).geodesicDomain ⟨p, (show TangentSpace I p from k.val)⟩ :=
    by rw [hComplete k.val k.2]; exact mem_univ t
  have he (t : ℝ) (k : K) : (Dg).maximalGeodesic ⟨p, (show TangentSpace I p from k.val)⟩ t = G t k :=
    ((Dg).maximalGeodesic_eq_expAt (hDom t k)).2
  have hScaleDom (t : ℝ) (k : K) :
      t • (show TangentSpace I p from k.val) ∈ (Dg).expDomainAt p :=
    ((Dg).maximalGeodesic_eq_expAt (hDom t k)).1
  have hContinuous : Continuous (fun z : ℝ × K ↦ G z.1 z.2) := by
    have hTime : Continuous (Prod.fst : ℝ × K → ℝ) := continuous_fst
    have hVector : Continuous (fun z : ℝ × K ↦ (z.2.val : E)) :=
      continuous_subtypeVal.comp continuous_snd
    have hArg : Continuous (fun z : ℝ × K ↦ z.1 • (z.2.val : E)) :=
      hTime.smul hVector
    exact ((Dg).mdifferentiableOn_expAt p).continuousOn.comp_continuous hArg
      (fun z ↦ hScaleDom z.1 z.2)
  have hLE (k : K) (s t : ℝ) (hst : s ≤ t) : (cones).CausalLE (G s k) (G t k) := by
    rw [← he s k, ← he t k]
    exact (hg k).causalLE_of_le (mem_univ s) (mem_univ t) hst
  have hZero (k : K) : G 0 k = p := (he 0 k).symm.trans ((Dg).maximalGeodesic_zero _)
  let U (n : ℕ) := {k : K | G (n : ℝ) k ∈ (cones).chronoFuture {p}}
  have hOpen (n : ℕ) : IsOpen (U n) :=
    ((cones).isOpen_chronoFuture {p}).preimage (hContinuous.comp (continuous_const.prodMk continuous_id))
  have hCover : (univ : Set K) ⊆ ⋃ n, U n := by
    intro k _
    obtain ⟨t, _, hFrom⟩ := hExit k.val k.2
    obtain ⟨n, hn⟩ := exists_nat_gt t
    have hFrom' : (cones).ChronoLT p (G t k) := (he t k) ▸ hFrom
    exact mem_iUnion.2 ⟨n, (cones).mem_chronoFuture_singleton.2
      (ConeStructure.ChronoLT.trans_causalLE o.isCausallyPlain_coneStructure hFrom' (hLE k t n hn.le))⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hOpen hCover
  let T : ℝ := (s.sup id : ℕ)
  have hT : 0 ≤ T := Nat.cast_nonneg _
  have hExitUniform (k : K) : (cones).ChronoLT p (G T k) := by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hs (mem_univ k))
    obtain ⟨hnS, hnU⟩ := mem_iUnion.1 hn
    have hnT : (n : ℝ) ≤ T := by
      exact Nat.cast_le.2 (Finset.le_sup (f := id) hnS : n ≤ s.sup id)
    exact ConeStructure.ChronoLT.trans_causalLE o.isCausallyPlain_coneStructure
      ((cones).mem_chronoFuture_singleton.1 hnU) (hLE k n T hnT)
  let F := {p} ∪ (fun z : ℝ × K ↦ G z.1 z.2) '' (Icc 0 T ×ˢ (univ : Set K))
  have hF : IsCompact F := isCompact_singleton.union
    ((isCompact_Icc.prod isCompact_univ).image hContinuous)
  have hEq : (cones).horismosFuture {p} = F \ (cones).chronoFuture {p} := by
    apply Subset.antisymm
    · intro q hq
      refine ⟨?_, hq.2⟩
      by_cases heq : p = q
      · exact Or.inl (mem_singleton_iff.2 heq.symm)
      have hPair : (cones).Horismos p q :=
        ⟨(cones).mem_causalFuture_singleton.1 hq.1,
          fun h ↦ hq.2 ((cones).mem_chronoFuture_singleton.2 h)⟩
      obtain ⟨w, hw, hwNull, _, hExp⟩ := TimeOrientation.exists_null_expAt_of_horismos (o := o) hPair heq
      let r : ℝ := @Norm.norm E inferInstance w
      have hr : 0 < r := by
        change 0 < ‖(show E from w)‖
        exact norm_pos_iff.mpr (fun h ↦ (cones).blunt p (h ▸ hw))
      let v : TangentSpace I p := r⁻¹ • w
      have hv : v ∈ K := by
        refine ⟨?_, ((cones).cone p).smul_mem (inv_pos.2 hr) hw, ?_⟩
        · change @Norm.norm E inferInstance (r⁻¹ • (show E from w)) = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
          exact inv_mul_cancel₀ hr.ne'
        · simp [v, pseudoInner_smul_left, pseudoInner_smul_right, hwNull]
      let k : K := ⟨v, hv⟩
      have hTrack : G r k = q := by
        dsimp only [G, k, v]
        rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, hExp]
      have hBound : r ≤ T := by
        by_contra hGt
        apply hq.2
        have hChrono := ConeStructure.ChronoLT.trans_causalLE o.isCausallyPlain_coneStructure
          (hExitUniform k) (hLE k T r (le_of_not_ge hGt))
        exact (cones).mem_chronoFuture_singleton.2 (hTrack ▸ hChrono)
      exact Or.inr ⟨(r, k), ⟨⟨hr.le, hBound⟩, mem_univ _⟩, hTrack⟩
    · rintro q ⟨hq, hNotFuture⟩
      refine ⟨?_, hNotFuture⟩
      rcases hq with hAt | ⟨⟨t, k⟩, ht, rfl⟩
      · rw [mem_singleton_iff.1 hAt]
        exact (cones).mem_causalFuture_singleton.2 ((cones).causalLE_refl p)
      · exact (cones).mem_causalFuture_singleton.2 (hZero k ▸ hLE k 0 t ht.1.1)
  rw [hEq]
  exact hF.diff ((cones).isOpen_chronoFuture {p})

end Coelestis.GeneralRelativity
