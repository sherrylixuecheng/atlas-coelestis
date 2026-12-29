import Coelestis.CriticalPhenomena.HarrisStripNormalization
import Mathlib.Tactic

/-!
# CP-125 · A fixed-aspect crossing criterion for the annular threshold proof

A left-to-right open crossing can be truncated to any shorter nonnegative
integer length, and its width allowance can be enlarged. A straight run of
(L) independent open bonds gives a probability lower bound (p^L) for the
length-(L), width-zero rectangle. With these facts, the rectangles in the
dyadic annuli are covered by a bound for ordinary (14m)-by-(2m) rectangles,
including the two small scales via straight runs.

The uniform bound for that fixed aspect ratio remains an explicit input.
See Bollobás and Riordan, arXiv:math/0410359, Corollary 7 and Theorem 8.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace Coelestis.CriticalPhenomena

private def rectRegion (L W : ℤ) : Set (ℤ × ℤ) :=
  {x | 0 ≤ x.1 ∧ x.1 ≤ L ∧ 0 ≤ x.2 ∧ x.2 ≤ W}

private theorem masked_adj {region : Set (ℤ × ℤ)} {ω : HarrisConfig} {u v : ℤ × ℤ} :
    (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω)).Adj u v ↔
      ∃ h : gridGraphZ2.Adj u v, ω ⟨s(u,v), gridGraphZ2.mem_edgeSet.mpr h⟩ = true ∧
        u ∈ region ∧ v ∈ region := by
  simp only [bondOpenGraph_adj, harrisOpenStripConfig, harrisStripConfig,
    MeasurableEquiv.apply_symm_apply, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro ⟨h, hOpen⟩
    split at hOpen
    · exact ⟨h, hOpen, ‹u ∈ region ∧ v ∈ region›⟩
    · contradiction
  · rintro ⟨h, hOpen, hu, hv⟩
    exact ⟨h, by simpa only [ite_eq_left (And.intro hu hv)] using hOpen⟩

private theorem masked_walk_support {region : Set (ℤ × ℤ)} {ω : HarrisConfig} {u v : ℤ × ℤ}
    (P : (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω)).Walk u v)
    (hu : u ∈ region) : ∀ x ∈ P.support, x ∈ region := by
  induction P with
  | nil => simpa
  | cons h Q ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun hEq ↦ hEq ▸ hu) (ih (masked_adj.mp h).2.2.2 x)

private theorem remask_walk {region region' : Set (ℤ × ℤ)} {ω : HarrisConfig} {u v : ℤ × ℤ}
    (P : (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω)).Walk u v)
    (hSupport : ∀ x ∈ P.support, x ∈ region') :
    Nonempty ((gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region' ω)).Walk u v) := by
  refine ⟨P.transfer _ ?_⟩
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have h := (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region ω)).mem_edgeSet.mp
      (P.edges_subset_edgeSet he)
    obtain ⟨hadj, hOpen, _, _⟩ := masked_adj.mp h
    exact (gridGraphZ2.bondOpenGraph (harrisOpenStripConfig region' ω)).mem_edgeSet.mpr
      (masked_adj.mpr ⟨hadj, hOpen, hSupport a (P.fst_mem_support_of_mem_edges he),
        hSupport b (P.snd_mem_support_of_mem_edges he)⟩)

/-- An open crossing of a longer and narrower integer rectangle supplies a crossing
after shortening it and allowing a wider strip. -/
theorem harris_openRectangleCrossing_subset {L W l w : ℤ}
    (hl : 0 ≤ l) (hLength : l ≤ L) (hWidth : W ≤ w) :
    harrisOpenRectangleCrossing L W ⊆ harrisOpenRectangleCrossing l w := by
  intro ω h
  obtain ⟨u, hu, hu₀, v, _, hvL, ⟨P⟩⟩ := h
  have hP : ∀ x ∈ P.support, x ∈ rectRegion L W := masked_walk_support P hu
  have hu' : u ∈ rectRegion l w := ⟨hu.1, hu₀ ▸ hl, hu.2.2.1, hu.2.2.2.trans hWidth⟩
  by_cases hl₀ : l = 0
  · exact ⟨u, hu', hu₀, u, hu', hu₀.trans hl₀.symm, ⟨Walk.nil⟩⟩
  have hout : u ∉ {x : ℤ × ℤ | l ≤ x.1} := by
    change ¬ l ≤ u.1
    omega
  have hin : v ∈ {x : ℤ × ℤ | l ≤ x.1} := by simpa [hvL] using hLength
  obtain ⟨a, b, hb, hab, hedge, Q, hBefore, hSub, _⟩ :=
    bk_walk_first_hit (S := {x : ℤ × ℤ | l ≤ x.1}) P hout hin
  have ha := hBefore a Q.end_mem_support
  change ¬ l ≤ a.1 at ha
  change l ≤ b.1 at hb
  obtain ⟨habGrid, hOpen, _, _⟩ := masked_adj.mp hab
  have hbEq : b.1 = l := by
    rcases grid_adj_cases habGrid with rfl | rfl | rfl | rfl <;> dsimp at hb ⊢ <;> omega
  have hQ (x : ℤ × ℤ) (hx : x ∈ Q.support) : x ∈ rectRegion l w := by
    have hOld := hP x (hSub x hx)
    have hBefore' := hBefore x hx
    change ¬ l ≤ x.1 at hBefore'
    exact ⟨hOld.1, by omega, hOld.2.2.1, hOld.2.2.2.trans hWidth⟩
  have hbOld := hP b (P.snd_mem_support_of_mem_edges hedge)
  have hb' : b ∈ rectRegion l w :=
    ⟨hbOld.1, le_of_eq hbEq, hbOld.2.2.1, hbOld.2.2.2.trans hWidth⟩
  obtain ⟨Q'⟩ := remask_walk Q hQ
  exact ⟨u, hu', hu₀, b, hb', hbEq, ⟨Q'.append (masked_adj.mpr
    ⟨habGrid, hOpen, hQ a Q.end_mem_support, hb'⟩).toWalk⟩⟩

/-- The probability of a horizontal open run of (L) bonds lower bounds the
crossing probability of the length-(L) rectangle even at width zero. -/
theorem harris_openRectangle_width_zero_lower (p : unitInterval) (L : ℕ) :
    (unitInterval.toNNReal p : ℝ≥0∞) ^ L ≤
      gridGraphZ2.bondMeasure p (harrisOpenRectangleCrossing L 0) := by
  let edge (i : Fin L) := horizGridEdge (i : ℕ) 0
  let pull (ω : HarrisConfig) : Fin L → Bool := fun i ↦ ω (edge i)
  let A : Set (Fin L → Bool) := {fun _ ↦ true}
  have hInj : Function.Injective edge := by
    intro i j hij
    apply Fin.ext
    exact_mod_cast (horizGridEdge_inj.mp hij).1
  have hMeas : Measurable pull := Measurable.of_eval fun i ↦ measurable_pi_apply (edge i)
  have hMap : (gridGraphZ2.bondMeasure p).map pull = bernoulliHomMeasure (Fin L) p := by
    rw [SimpleGraph.bondMeasure_def]
    exact map_precomp_bernoulliHomMeasure hInj p
  have hSub : pull ⁻¹' A ⊆ harrisOpenRectangleCrossing L 0 := by
    intro ω hω
    have hRun : pull ω = fun _ ↦ true := hω
    let H := gridGraphZ2.bondOpenGraph (harrisOpenStripConfig (rectRegion L 0) ω)
    have hWalk (k : ℕ) (hk : k ≤ L) : H.Walk (0, 0) ((k : ℤ), 0) := by
      induction k with
      | zero => exact Walk.nil
      | succ k ih =>
        have hEdge : ω (horizGridEdge (k : ℤ) 0) = true :=
          congrFun hRun ⟨k, hk⟩
        have hGrid : gridGraphZ2.Adj ((k : ℤ), 0) ((k.succ : ℤ), 0) := by
          simpa only [Nat.cast_succ] using gridGraphZ2_adj_add_one_fst (k : ℤ) 0
        have hω' : ω ⟨s(((k : ℤ), 0), ((k.succ : ℤ), 0)), gridGraphZ2.mem_edgeSet.mpr hGrid⟩ =
            true := by
          rw [show (⟨s(((k : ℤ), 0), ((k.succ : ℤ), 0)), gridGraphZ2.mem_edgeSet.mpr hGrid⟩ :
            gridGraphZ2.edgeSet) = horizGridEdge (k : ℤ) 0 from
            Subtype.ext (by simp only [coe_horizGridEdge, Nat.cast_succ])]
          exact hEdge
        have hkL : (k : ℤ) ≤ (L : ℤ) := by omega
        have hkL' : (k.succ : ℤ) ≤ (L : ℤ) := by omega
        have hkIn : ((k : ℤ), (0 : ℤ)) ∈ rectRegion L 0 :=
          ⟨by omega, hkL, le_rfl, le_rfl⟩
        have hkIn' : ((k.succ : ℤ), (0 : ℤ)) ∈ rectRegion L 0 :=
          ⟨by omega, hkL', le_rfl, le_rfl⟩
        exact (ih (by omega)).append (masked_adj.mpr ⟨hGrid, hω', hkIn, hkIn'⟩).toWalk
    exact ⟨(0, 0), ⟨le_rfl, by omega, le_rfl, le_rfl⟩, rfl,
      ((L : ℤ), 0), ⟨by omega, le_rfl, le_rfl, le_rfl⟩, rfl, ⟨hWalk L le_rfl⟩⟩
  calc
    (unitInterval.toNNReal p : ℝ≥0∞) ^ L =
        bernoulliHomMeasure (Fin L) p A := by
      simp [A, bernoulliHomMeasure_def]
    _ = gridGraphZ2.bondMeasure p (pull ⁻¹' A) := by
      rw [← hMap, Measure.map_apply hMeas (measurableSet_singleton _)]
    _ ≤ gridGraphZ2.bondMeasure p (harrisOpenRectangleCrossing L 0) := measure_mono hSub

/-- A uniform positive crossing bound for the (14m)-by-(2m) rectangles
at all positive integer scales implies square-lattice criticality at one half. -/
theorem harris_half_threshold_of_fixed_aspect_bounds {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hProb : ∀ m : ℕ, 0 < m → ε ≤ gridGraphZ2.bondMeasure harrisHalf
      (harrisOpenRectangleCrossing (14 * (m : ℤ)) (2 * (m : ℤ))))
    (x : Fin 2 → ℤ) : (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  let q : ℝ≥0∞ := unitInterval.toNNReal harrisHalf
  have hq : q = ENNReal.ofReal (1 / 2) := by
    dsimp only [q]
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    rfl
  have hqPos : 0 < q := by rw [hq]; positivity
  have hqLe : q ≤ 1 := by rw [hq]; norm_num
  have hMin : min ε (q ^ 6) ≠ 0 :=
    ne_of_gt (lt_min (pos_iff_ne_zero.mpr hε) (pos_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt hqPos))))
  apply harris_half_threshold_of_ordinary_rectangle_bounds hMin _ x
  intro n
  cases n with
  | zero =>
    have hPow : q ^ 6 ≤ q ^ 2 := pow_le_pow_of_le_one hqPos.le hqLe (by decide)
    exact (min_le_right _ _).trans (hPow.trans (harris_openRectangle_width_zero_lower harrisHalf 2))
  | succ n =>
    cases n with
    | zero =>
      exact (min_le_right _ _).trans ((harris_openRectangle_width_zero_lower harrisHalf 6).trans
        (measure_mono (harris_openRectangleCrossing_subset (by decide) le_rfl (by decide))))
    | succ n =>
      let t : ℕ := 2 ^ n
      let m : ℕ := 2 * t - 1
      have ht : 0 < t := by dsimp [t]; positivity
      have hm : 0 < m := by dsimp [m]; omega
      have hmCast : (m : ℤ) = 2 * (t : ℤ) - 1 := by dsimp [m]; omega
      have hInner : (((2 : ℕ) ^ (n + 1 + 1) : ℕ) : ℤ) = 4 * (t : ℤ) := by
        simp [t, pow_succ]
        ring
      have hOuter : (((2 : ℕ) ^ (n + 1 + 1 + 1) : ℕ) : ℤ) = 8 * (t : ℤ) := by
        simp [t, pow_succ]
        ring
      change min ε (q ^ 6) ≤ gridGraphZ2.bondMeasure harrisHalf
        (harrisOpenRectangleCrossing (2 * ((((2 : ℕ) ^ (n + 1 + 1 + 1) : ℕ) : ℤ) - 1))
          ((((2 : ℕ) ^ (n + 1 + 1 + 1) : ℕ) : ℤ) - 1 -
            (((2 : ℕ) ^ (n + 1 + 1) : ℕ) : ℤ)))
      rw [hInner, hOuter]
      exact (min_le_left _ _).trans ((hProb m hm).trans (measure_mono
        (harris_openRectangleCrossing_subset (by omega) (by omega) (by omega))))

end Coelestis.CriticalPhenomena
