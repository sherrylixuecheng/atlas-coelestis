import Coelestis.CriticalPhenomena.HarrisDyadicStripEvents
import Mathlib.Tactic

/-!
# CP-124 · A single rectangular crossing family for the annular threshold criterion

All four dual-open strip crossings in the square annulus of radii (r,R)
have the same probability as the ordinary left-to-right crossing of
([0,2R]\times[0,R-r]) at the complementary bond density. The changes of
coordinates are translations or a coordinate swap followed by a translation.
At density one half, one lower bound for this family of rectangles supplies
all four hypotheses of the dyadic enclosure criterion.

The uniform rectangular crossing bound remains an input. See Bollobás and
Riordan, arXiv:math/0410359, Corollary 7, Theorem 8 and Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace Coelestis.CriticalPhenomena

/-- Keep only original open bonds whose endpoints both belong to the prescribed region. -/
noncomputable def harrisOpenStripConfig (region : Set (ℤ × ℤ)) (ω : HarrisConfig) : HarrisConfig :=
  harrisStripConfig region (planarDualConfigEquiv.symm ω)

/-- The unshifted lattice rectangle's left-to-right open crossing event. -/
def harrisOpenRectangleCrossing (L W : ℤ) : Set HarrisConfig :=
  {ω | ∃ u ∈ ({p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ W} : Set (ℤ × ℤ)),
    u.1 = 0 ∧ ∃ v ∈ ({p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ W} : Set (ℤ × ℤ)),
      v.1 = L ∧
        (gridGraphZ2.bondOpenGraph
          (harrisOpenStripConfig {p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ W} ω)).Reachable u v}

private def openStripEvent (region start finish : Set (ℤ × ℤ)) : Set HarrisConfig :=
  {ω | ∃ u ∈ region ∩ start, ∃ v ∈ region ∩ finish,
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω)).Reachable u v}

private theorem harris_openStripConfig_apply (region : Set (ℤ × ℤ)) (ω : HarrisConfig)
    (e : gridGraphZ2.edgeSet) :
    harrisOpenStripConfig region ω e =
      (if ∀ x ∈ e.val, x ∈ region then ω e else false) := by
  classical
  simp only [harrisOpenStripConfig, harrisStripConfig, MeasurableEquiv.apply_symm_apply]

private theorem openStripEvent_measurable (region start finish : Set (ℤ × ℤ)) :
    MeasurableSet (openStripEvent region start finish) := by
  have hCfg : Measurable (harrisOpenStripConfig region) :=
    Measurable.of_eval fun e ↦ by
      by_cases h : ∀ x ∈ e.val, x ∈ region
      · simpa only [harris_openStripConfig_apply, ite_eq_left h] using measurable_pi_apply e
      · simpa only [harris_openStripConfig_apply, ite_eq_right h] using
          (measurable_const (a := false) : Measurable (fun _ : HarrisConfig ↦ false))
  rw [show openStripEvent region start finish =
      ⋃ u ∈ region ∩ start, ⋃ v ∈ region ∩ finish,
        harrisOpenStripConfig region ⁻¹' gridGraphZ2.bondConnEvent u v by
    ext ω
    simp only [openStripEvent, mem_ofPred_eq, mem_iUnion, mem_preimage,
      SimpleGraph.mem_bondConnEvent, exists_prop]]
  exact MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦
    MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦
      (gridGraphZ2.measurableSet_bondConnEvent u v).preimage hCfg

private def stripPullConfig (e : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig) : HarrisConfig :=
  fun a ↦ ω (e.toHom.mapEdgeSet a)

private def openStripIso (e : gridGraphZ2 ≃g gridGraphZ2) (ω : HarrisConfig)
    {region region' : Set (ℤ × ℤ)} (hRegion : ∀ x, e x ∈ region' ↔ x ∈ region) :
    gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region (stripPullConfig e ω)) ≃g
      gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region' ω) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    change (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region' ω)).Adj (e u) (e v) ↔
      (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region (stripPullConfig e ω))).Adj u v
    have hEnds : (∀ x ∈ s(e u, e v), x ∈ region') ↔ (∀ x ∈ s(u, v), x ∈ region) := by
      simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, hRegion]
    simp only [bondOpenGraph_adj, harris_openStripConfig_apply]
    by_cases hInside : ∀ x ∈ s(u, v), x ∈ region
    · simp only [ite_eq_left hInside, ite_eq_left (hEnds.mpr hInside)]
      exact ⟨fun ⟨h, hw⟩ ↦ ⟨e.map_adj_iff.mp h, hw⟩,
        fun ⟨h, hw⟩ ↦ ⟨e.map_adj_iff.mpr h, hw⟩⟩
    · simp only [ite_eq_right hInside, ite_eq_right (fun h ↦ hInside (hEnds.mp h)),
        Bool.false_eq_true, exists_false]

private theorem openStripEvent_iso_measure (e : gridGraphZ2 ≃g gridGraphZ2) (p : unitInterval)
    {region start finish region' start' finish' : Set (ℤ × ℤ)}
    (hRegion : ∀ x, e x ∈ region' ↔ x ∈ region)
    (hStart : ∀ x, e x ∈ start' ↔ x ∈ start)
    (hFinish : ∀ x, e x ∈ finish' ↔ x ∈ finish) :
    gridGraphZ2.bondMeasure p (openStripEvent region start finish) =
      gridGraphZ2.bondMeasure p (openStripEvent region' start' finish') := by
  have hPre : stripPullConfig e ⁻¹' openStripEvent region start finish =
      openStripEvent region' start' finish' := by
    ext ω
    let f := openStripIso e ω hRegion
    change (∃ u ∈ region ∩ start, ∃ v ∈ region ∩ finish,
      (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region (stripPullConfig e ω))).Reachable u v) ↔
      ∃ u ∈ region' ∩ start', ∃ v ∈ region' ∩ finish',
        (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region' ω)).Reachable u v
    constructor
    · rintro ⟨u, hu, v, hv, h⟩
      exact ⟨e u, ⟨(hRegion u).mpr hu.1, (hStart u).mpr hu.2⟩,
        e v, ⟨(hRegion v).mpr hv.1, (hFinish v).mpr hv.2⟩, f.reachable_iff.mpr h⟩
    · rintro ⟨u, hu, v, hv, h⟩
      obtain ⟨a, rfl⟩ := e.surjective u
      obtain ⟨b, rfl⟩ := e.surjective v
      exact ⟨a, ⟨(hRegion a).mp hu.1, (hStart a).mp hu.2⟩,
        b, ⟨(hRegion b).mp hv.1, (hFinish b).mp hv.2⟩, f.reachable_iff.mp h⟩
  have hMeas : Measurable (stripPullConfig e) :=
    Measurable.of_eval fun a ↦ measurable_pi_apply (e.toHom.mapEdgeSet a)
  have hMap : (gridGraphZ2.bondMeasure p).map (stripPullConfig e) = gridGraphZ2.bondMeasure p := by
    rw [SimpleGraph.bondMeasure_def]
    exact map_precomp_bernoulliHomMeasure (Hom.mapEdgeSet.injective e.toHom e.injective) p
  rw [← hPre, ← Measure.map_apply hMeas (openStripEvent_measurable _ _ _), hMap]

private theorem dualStripEvent_measure (p : unitInterval)
    (region start finish : Set (ℤ × ℤ)) :
    gridGraphZ2.bondMeasure p (harrisDualStripEvent region start finish) =
      gridGraphZ2.bondMeasure (unitInterval.symm p) (openStripEvent region start finish) := by
  have hPre : planarDualConfigEquiv ⁻¹' openStripEvent region start finish =
      harrisDualStripEvent region start finish := by
    ext ω
    simp only [openStripEvent, mem_preimage, mem_ofPred_eq,
      harrisOpenStripConfig, MeasurableEquiv.symm_apply_apply, harrisDualStripEvent]
  rw [← hPre, ← Measure.map_apply planarDualConfigEquiv.measurable (openStripEvent_measurable _ _ _),
    SimpleGraph.bondMeasure_def, map_planarDualConfigEquiv_bernoulliHomMeasure,
    ← SimpleGraph.bondMeasure_def]

private theorem openRectangleCrossing_eq (L W : ℤ) :
    harrisOpenRectangleCrossing L W =
      openStripEvent {p | 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2 ∧ p.2 ≤ W}
        {p | p.1 = 0} {p | p.1 = L} := by
  ext ω
  simp only [harrisOpenRectangleCrossing, openStripEvent, mem_ofPred_eq, mem_inter_iff]
  aesop

private theorem grid_swap_translate_apply (t v : ℤ × ℤ) :
    (gridSwapIso.trans (gridTranslateIso t)) v = v.swap + t := rfl

/-- All four annular dual crossings reduce to one ordinary left-to-right rectangle crossing
at the complementary Bernoulli density. -/
theorem harris_annulusStrip_measure_eq_rectangle (p : unitInterval) (R r : ℤ) (j : Fin 4) :
    gridGraphZ2.bondMeasure p (harrisAnnulusStripEvent R r j) =
      gridGraphZ2.bondMeasure (unitInterval.symm p) (harrisOpenRectangleCrossing (2 * R) (R - r)) := by
  rw [openRectangleCrossing_eq]
  fin_cases j <;> simp only [harrisAnnulusStripEvent, dualStripEvent_measure]
  · apply openStripEvent_iso_measure (gridSwapIso.trans (gridTranslateIso (R, R))) <;>
      intro x <;>
      simp only [grid_swap_translate_apply,
        Prod.fst_add, Prod.snd_add, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq] <;> omega
  · apply openStripEvent_iso_measure (gridTranslateIso (R, R)) <;>
      intro x <;> simp only [gridTranslateIso_apply, Prod.fst_add, Prod.snd_add, mem_ofPred_eq] <;> omega
  · apply openStripEvent_iso_measure (gridSwapIso.trans (gridTranslateIso (R, -r))) <;>
      intro x <;>
      simp only [grid_swap_translate_apply,
        Prod.fst_add, Prod.snd_add, Prod.fst_swap, Prod.snd_swap, mem_ofPred_eq] <;> omega
  · apply openStripEvent_iso_measure (gridTranslateIso (R, -r)) <;>
      intro x <;> simp only [gridTranslateIso_apply, Prod.fst_add, Prod.snd_add, mem_ofPred_eq] <;> omega

/-- At density one half a positive uniform lower bound for the one ordinary rectangle family
used by the dyadic annuli suffices for the square-lattice critical threshold. -/
theorem harris_half_threshold_of_ordinary_rectangle_bounds {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hProb : ∀ n : ℕ, let R : ℤ := (((2 : ℕ) ^ (n + 1) : ℕ) : ℤ) - 1
      let r : ℤ := ((2 : ℕ) ^ n : ℕ)
      ε ≤ gridGraphZ2.bondMeasure harrisHalf (harrisOpenRectangleCrossing (2 * R) (R - r)))
    (x : Fin 2 → ℤ) : (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  apply harris_half_threshold_of_dyadic_strip_events hε _ x
  intro n j
  rw [harris_annulusStrip_measure_eq_rectangle, unitInterval_symm_harrisHalf]
  exact hProb n

end Coelestis.CriticalPhenomena
