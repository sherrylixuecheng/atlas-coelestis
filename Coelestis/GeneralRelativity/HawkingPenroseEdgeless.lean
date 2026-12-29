import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.LimitCurve
import PseudoRiemannian.ToMathlib.Geometry.Manifold.Causality.PushUp

/-!
# GR-14 · The horismos of an achronal set without edge

Use the standard local timelike bypass definition of the edge. A
causal curve from the closed achronal source to an exterior horismos
point has a last source hit. Immediately after this hit the curve
is outside the chronological future of the source. Push-up and
strong causality produce a timelike bypass of the last hit in every
open neighborhood, contradicting edgelessness.

Vendor geometry: or4nge19/pseudo-riemannian, Apache-2.0, pin
751b4067a720b412fc74e26d6fbdbc46fa408045. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set Filter Manifold
open scoped Topology Manifold

namespace Coelestis.GeneralRelativity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Chronology through an open neighborhood is witnessed by an actual timelike segment
    whose full image stays in the neighborhood. -/
def hawkingPenroseChronoIn (C : ConeStructure I M) (U : Set M) (p q : M) : Prop :=
  ∃ γ : ℝ → M, C.IsTimelikeCurveOn γ (Icc 0 1) ∧ γ 0 = p ∧ γ 1 = q ∧
    MapsTo γ (Icc 0 1) U

/-- The edge of an achronal set consists of points of its closure which every open neighborhood
    allows a timelike segment to bypass, from the local past of the point to its local future. -/
def hawkingPenroseCausalEdge (C : ConeStructure I M) (S : Set M) : Set M :=
  {x | x ∈ closure S ∧ ∀ U : Set M, IsOpen U → x ∈ U →
    ∃ (a b : ℝ) (γ : ℝ → M), a < b ∧ C.IsTimelikeCurveOn γ (Icc a b) ∧
      hawkingPenroseChronoIn C U (γ a) x ∧ hawkingPenroseChronoIn C U x (γ b) ∧
      MapsTo γ (Icc a b) (U \ S)}

/-- A closed achronal set with empty edge equals its future horismos. -/
theorem hawking_penrose_horismosFuture_eq_of_achronal_edgeless
    {C : ConeStructure I M} (hPlain : C.IsCausallyPlain)
    (hStrong : C.IsStronglyCausalOn (univ : Set M))
    (hLocalPast : ∀ x, x ∈ closure (C.chronoPast {x}))
    (hLocalFuture : ∀ x, x ∈ closure (C.chronoFuture {x}))
    {S : Set M} (hS : IsClosed S) (hAchronal : C.IsAchronal S)
    (hEdgeless : hawkingPenroseCausalEdge C S = ∅) :
    C.horismosFuture S = S := by
  classical
  have hTrappedChrono {p q : M} {U V : Set M}
      (hV : ∀ γ : ℝ → M, C.IsCausalCurveOn γ (Icc 0 1) →
        γ 0 ∈ V → γ 1 ∈ V → MapsTo γ (Icc 0 1) U)
      (hp : p ∈ V) (hq : q ∈ V) (hPQ : C.ChronoLT p q) :
      hawkingPenroseChronoIn C U p q := by
    obtain ⟨γ, hγ, ha, hb⟩ := hPQ
    exact ⟨γ, hγ, ha, hb, hV γ hγ.isCausalCurveOn (ha.symm ▸ hp) (hb.symm ▸ hq)⟩
  apply Subset.antisymm _ _
  · intro q hq
    by_contra hOutside
    obtain ⟨p, hp, hPQ⟩ := hq.1
    obtain ⟨γ, hγ, hFrom, hTo⟩ := (C.causalLE_iff.1 hPQ).resolve_left (fun he ↦ hOutside (he ▸ hp))
    let hits := Icc (0 : ℝ) 1 ∩ γ ⁻¹' S
    have hHits : IsCompact hits := isCompact_Icc.of_isClosed_subset
      (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hS) inter_subset_left
    have hAtZero : (0 : ℝ) ∈ hits := ⟨⟨le_rfl, zero_le_one⟩, by change γ 0 ∈ S; rwa [hFrom]⟩
    obtain ⟨t, ht⟩ := hHits.exists_isGreatest ⟨0, hAtZero⟩
    have htOne : t < 1 := by
      refine lt_of_le_of_ne ht.1.1.2 fun he ↦ hOutside ?_
      have hHit : γ t ∈ S := ht.1.2
      rwa [he, hTo] at hHit
    have hTendsto : Tendsto γ (𝓝[>] t) (𝓝 (γ t)) :=
      (hγ.continuousOn t ht.1.1).tendsto.mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioc_mem_nhdsGT htOne)
          fun _ hu ↦ ⟨ht.1.1.1.trans hu.1.le, hu.2⟩))
    have hEdge : γ t ∈ hawkingPenroseCausalEdge C S := by
      refine ⟨subset_closure ht.1.2, fun U hU hAt ↦ ?_⟩
      obtain ⟨V, hV, hVU, hTrap⟩ := hStrong (γ t) (mem_univ _) U (hU.mem_nhds hAt)
      obtain ⟨a, haV, haPast⟩ := mem_closure_iff_nhds.1 (hLocalPast (γ t)) V hV
      have ha : C.ChronoLT a (γ t) := C.mem_chronoPast_singleton.1 haPast
      obtain ⟨O, hOV, hO, hAtO⟩ := mem_nhds_iff.1 hV
      obtain ⟨u, huO, hu⟩ :=
        ((hTendsto.eventually (hO.mem_nhds hAtO)).and (Ioc_mem_nhdsGT htOne)).exists
      have huV := hOV huO
      have huIcc : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.1.1.trans hu.1.le, hu.2⟩
      have huS : γ u ∉ S := fun h ↦ hu.1.not_ge (ht.2 ⟨huIcc, h⟩)
      have hNotFuture : γ u ∉ C.chronoFuture S := by
        rintro ⟨w, hw, hwu⟩
        have hUQ := hγ.causalLE_of_le huIcc (right_mem_Icc.2 zero_le_one) hu.2
        rw [hTo] at hUQ
        exact hq.2 ⟨w, hw, ConeStructure.ChronoLT.trans_causalLE hPlain hwu hUQ⟩
      obtain ⟨W, hW, _, hTrapW⟩ := hStrong (γ u) (mem_univ _) (U \ S)
        ((hU.sdiff hS).mem_nhds ⟨hVU huV, huS⟩)
      obtain ⟨b, hbVW, hbFuture⟩ := mem_closure_iff_nhds.1 (hLocalFuture (γ u)) (O ∩ W)
        (inter_mem (hO.mem_nhds huO) hW)
      have hb : C.ChronoLT (γ u) b := C.mem_chronoFuture_singleton.1 hbFuture
      have hTU := (hγ.causalPrec_of_lt ht.1.1 huIcc hu.1).causalLE
      have hA := hTrappedChrono hTrap haV (mem_of_mem_nhds hV) ha
      have hB := hTrappedChrono hTrap (mem_of_mem_nhds hV) (hOV hbVW.1)
        (ConeStructure.CausalLE.trans_chronoLT hPlain hTU hb)
      obtain ⟨α, hα, hα0, hα1, hαU⟩ := hTrappedChrono hTrap haV huV
        (ConeStructure.ChronoLT.trans_causalLE hPlain ha hTU)
      obtain ⟨β, hβ, hβ0, hβ1, hβU⟩ := hTrappedChrono hTrapW
        (mem_of_mem_nhds hW) hbVW.2 hb
      have hαAway : MapsTo α (Icc 0 1) (U \ S) := by
        intro v hv
        refine ⟨hαU hv, fun hIn ↦ ?_⟩
        rcases hv.2.eq_or_lt with rfl | hlt
        · exact huS (hα1 ▸ hIn)
        · apply hNotFuture
          exact ⟨α v, hIn, hα1 ▸ hα.chronoLT_of_lt hv (right_mem_Icc.2 zero_le_one) hlt⟩
      let tail (r : ℝ) := β (r - 1)
      have hTail : C.IsTimelikeCurveOn tail (Icc 1 2) := by
        have hSub : Icc (1 : ℝ) 2 ⊆ (fun r : ℝ ↦ 1 * r + -1) ⁻¹' Icc 0 1 := by
          intro r hr
          change 1 * r + -1 ∈ Icc (0 : ℝ) 1
          exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
        simpa only [tail, one_mul, sub_eq_add_neg] using
          (hβ.comp_mul_add_of_pos one_pos (-1)).mono hSub ordConnected_Icc
      have hTail1 : tail 1 = γ u := by simpa [tail] using hβ0
      have hTail2 : tail 2 = b := by
        change β ((2 : ℝ) - 1) = b
        rw [show (2 : ℝ) - 1 = 1 by norm_num, hβ1]
      let joined := (Iic (1 : ℝ)).piecewise α tail
      have hLeft : EqOn joined α (Icc 0 1) :=
        (piecewise_eqOn _ _ _).mono Icc_subset_Iic_self
      have hRight : EqOn tail joined (Icc 1 2) :=
        (eqOn_piecewise_Iic (hα1.trans hTail1.symm)).mono Icc_subset_Ici_self
      have hJoined := (hα.congr hLeft.symm).union_Icc (hTail.congr hRight)
      have hJoinFrom : joined 0 = a := (hLeft (left_mem_Icc.2 zero_le_one)).trans hα0
      have hJoinTo : joined 2 = b :=
        (hRight (right_mem_Icc.2 (by norm_num : (1 : ℝ) ≤ 2))).symm.trans hTail2
      refine ⟨0, 2, joined, by norm_num, hJoined, hJoinFrom.symm ▸ hA, hJoinTo.symm ▸ hB, ?_⟩
      intro r hr
      by_cases hr' : r ≤ 1
      · rw [hLeft ⟨hr.1, hr'⟩]
        exact hαAway ⟨hr.1, hr'⟩
      · rw [← hRight ⟨le_of_not_ge hr', hr.2⟩]
        change β (r - 1) ∈ U \ S
        exact hβU ⟨by linarith [show 1 ≤ r from le_of_not_ge hr'], by linarith [hr.2]⟩
    rw [hEdgeless] at hEdge
    exact hEdge
  · intro p hp
    refine ⟨⟨p, hp, C.causalLE_iff.2 (Or.inl rfl)⟩, ?_⟩
    rintro ⟨q, hq, hqp⟩
    exact hAchronal q hq p hp hqp

end Coelestis.GeneralRelativity
