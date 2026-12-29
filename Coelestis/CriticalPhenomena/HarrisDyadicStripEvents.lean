import Coelestis.CriticalPhenomena.HarrisAnnulusStripCrossings
import Coelestis.CriticalPhenomena.HarrisFiniteEnclosures
import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Tactic

/-!
# CP-123 · Harris–Kesten conditional on concrete annular strip crossing bounds

At density one half, a uniform positive probability for each of four specified
dual-open strip crossings at every dyadic scale implies the critical threshold.
Each crossing uses only the primal bonds dual to bonds inside its strip. The
annular coordinate blocks are disjoint, and Harris–FKG gives a common lower
bound for the joint crossing event. The four walks then close a finite primal
boundary about the origin.

The individual rectangular crossing probability bound is the remaining
probabilistic input. See Bollobás and Riordan, arXiv:math/0410359,
Theorem 8 and Figure 5.
-/

set_option autoImplicit false

open SimpleGraph Combinatorics.Grid Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Coelestis.CriticalPhenomena

/-- Keep only dual bonds whose two ends belong to the indicated region. -/
noncomputable def harrisStripConfig (region : Set (ℤ × ℤ)) (ω : HarrisConfig) : HarrisConfig :=
  fun e ↦ by
    classical
    exact if ∀ x ∈ e.val, x ∈ region then planarDualConfigEquiv ω e else false

/-- A dual-open walk from the start side to the finish side inside the region. -/
def harrisDualStripEvent (region start finish : Set (ℤ × ℤ)) : Set HarrisConfig :=
  {ω | ∃ u ∈ region ∩ start, ∃ v ∈ region ∩ finish,
    (gridGraphZ2.bondOpenGraph (harrisStripConfig region ω)).Reachable u v}

/-- Left, bottom, right and top strip crossing events in a square annulus. -/
def harrisAnnulusStripEvent (R r : ℤ) : Fin 4 → Set HarrisConfig
  | 0 => harrisDualStripEvent {x | -R ≤ x.1 ∧ x.1 ≤ -r ∧ -R ≤ x.2 ∧ x.2 ≤ R}
      {x | x.2 = -R} {x | x.2 = R}
  | 1 => harrisDualStripEvent {x | -R ≤ x.2 ∧ x.2 ≤ -r ∧ -R ≤ x.1 ∧ x.1 ≤ R}
      {x | x.1 = -R} {x | x.1 = R}
  | 2 => harrisDualStripEvent {x | r ≤ x.1 ∧ x.1 ≤ R ∧ -R ≤ x.2 ∧ x.2 ≤ R}
      {x | x.2 = -R} {x | x.2 = R}
  | 3 => harrisDualStripEvent {x | r ≤ x.2 ∧ x.2 ≤ R ∧ -R ≤ x.1 ∧ x.1 ≤ R}
      {x | x.1 = -R} {x | x.1 = R}

private theorem harris_stripConfig_antitone (region : Set (ℤ × ℤ)) :
    Antitone (harrisStripConfig region) := by
  intro ω η h e
  unfold harrisStripConfig
  split
  · simp only [planarDualConfigEquiv_apply]
    have hNot : ∀ a b : Bool, a ≤ b → (!b) ≤ !a := by decide
    exact hNot _ _ (h (planarDualEdgeEquiv.symm e))
  · exact le_rfl

private theorem harris_dualStrip_isLowerSet (region start finish : Set (ℤ × ℤ)) :
    IsLowerSet (harrisDualStripEvent region start finish) := by
  rintro ω η h ⟨u, hu, v, hv, huv⟩
  exact ⟨u, hu, v, hv, huv.mono
    (gridGraphZ2.bondOpenGraph_mono (harris_stripConfig_antitone region h))⟩

private theorem harris_region_edge_closed {region : Set (ℤ × ℤ)} {ω : HarrisConfig}
    {u v : ℤ × ℤ} (h : (gridGraphZ2.bondOpenGraph (harrisStripConfig region ω)).Adj u v) :
    u ∈ region ∧ v ∈ region := by
  obtain ⟨hadj, hOpen⟩ := (gridGraphZ2.bondOpenGraph_adj _ _ _).mp h
  unfold harrisStripConfig at hOpen
  split at hOpen
  · rename_i hRegion
    exact ⟨hRegion u (Sym2.mem_mk_left _ _), hRegion v (Sym2.mem_mk_right _ _)⟩
  · contradiction

private theorem harris_region_walk_support {region : Set (ℤ × ℤ)} {ω : HarrisConfig}
    {u v : ℤ × ℤ} (P : (gridGraphZ2.bondOpenGraph (harrisStripConfig region ω)).Walk u v)
    (hu : u ∈ region) : ∀ x ∈ P.support, x ∈ region := by
  induction P with
  | nil => simpa
  | cons hadj tail ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    exact hx.elim (fun heq ↦ heq ▸ hu) (ih (harris_region_edge_closed hadj).2 x)

private theorem harris_strip_open_le (region : Set (ℤ × ℤ)) (ω : HarrisConfig) :
    gridGraphZ2.bondOpenGraph (harrisStripConfig region ω) ≤
      gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω) := by
  apply gridGraphZ2.bondOpenGraph_mono
  intro e
  unfold harrisStripConfig
  split
  · exact le_rfl
  · exact Bool.false_le _

/-- A crossing event supplies a dual-open walk with support entirely inside the strip. -/
theorem harris_dualStrip_walk {region start finish : Set (ℤ × ℤ)} {ω : HarrisConfig}
    (h : ω ∈ harrisDualStripEvent region start finish) :
    ∃ u ∈ start, ∃ v ∈ finish, ∃ P : (gridGraphZ2.bondOpenGraph (planarDualConfigEquiv ω)).Walk u v,
      ∀ x ∈ P.support, x ∈ region := by
  obtain ⟨u, hu, v, hv, ⟨P⟩⟩ := h
  refine ⟨u, hu.2, v, hv.2, P.mapLe (harris_strip_open_le region ω), ?_⟩
  simpa only [Walk.support_mapLe_eq_support] using harris_region_walk_support P hu.1

private theorem harris_dualStrip_measurable {B : Set gridGraphZ2.edgeSet}
    (region start finish : Set (ℤ × ℤ))
    (hB : ∀ e : gridGraphZ2.edgeSet, (∀ x ∈ e.val, x ∈ region) → planarDualEdgeEquiv.symm e ∈ B) :
    @MeasurableSet _ (TauCeti.Probability.blockSigma (fun e ω ↦ ω e) B)
      (harrisDualStripEvent region start finish) := by
  have hCfg : Measurable[TauCeti.Probability.blockSigma (fun e ω ↦ ω e) B]
      (harrisStripConfig region) := by
    refine @Measurable.of_eval _ _ _
      (TauCeti.Probability.blockSigma (fun e (ω : HarrisConfig) ↦ ω e) B) _
      (harrisStripConfig region) fun e ↦ ?_
    by_cases hRegion : ∀ x ∈ e.val, x ∈ region
    · have hEval := TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun e (ω : HarrisConfig) ↦ ω e) (hB e hRegion)
      simpa only [harrisStripConfig, ite_eq_left hRegion, planarDualConfigEquiv_apply, Function.comp_def]
        using (measurable_of_finite Bool.not).comp hEval
    · simpa only [harrisStripConfig, ite_eq_right hRegion] using
        (measurable_const (a := false) : Measurable[TauCeti.Probability.blockSigma (fun e ω ↦ ω e) B]
          (fun _ : HarrisConfig ↦ false))
  rw [show harrisDualStripEvent region start finish =
      ⋃ u ∈ region ∩ start, ⋃ v ∈ region ∩ finish,
        harrisStripConfig region ⁻¹' gridGraphZ2.bondConnEvent u v by
    ext ω
    simp only [harrisDualStripEvent, mem_ofPred_eq, mem_iUnion, mem_preimage,
      SimpleGraph.mem_bondConnEvent, exists_prop]]
  exact MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦
    MeasurableSet.biUnion (Set.to_countable _) fun v _ ↦
      (gridGraphZ2.measurableSet_bondConnEvent u v).preimage hCfg

private def annulusInner (n : ℕ) : ℤ := ((2 : ℕ) ^ n : ℕ)
private def annulusOuter (n : ℕ) : ℤ := ((2 : ℕ) ^ (n + 1) : ℕ) - 1

private theorem annulus_inner_pos (n : ℕ) : 0 < annulusInner n := by
  unfold annulusInner
  positivity

private theorem annulus_inner_le_outer (n : ℕ) : annulusInner n ≤ annulusOuter n := by
  have h := annulus_inner_pos n
  unfold annulusInner annulusOuter at *
  rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  omega

private noncomputable def harrisDualAnnulusBlock (n : ℕ) : Set gridGraphZ2.edgeSet :=
  {e | ∀ p ∈ (planarDualEdgeEquiv e).val,
    annulusInner n ≤ (max p.1.natAbs p.2.natAbs : ℕ) ∧
    (max p.1.natAbs p.2.natAbs : ℕ) ≤ annulusOuter n}

private theorem harris_dualAnnulus_blocks_disjoint :
    Pairwise (fun i j ↦ Disjoint (harrisDualAnnulusBlock i) (harrisDualAnnulusBlock j)) := by
  suffices ∀ i j : ℕ, i < j → Disjoint (harrisDualAnnulusBlock i) (harrisDualAnnulusBlock j) by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact this i j h
    · exact (this j i h).symm
  intro i j hij
  apply Set.disjoint_left.mpr
  intro e hi hj
  obtain ⟨p, hp⟩ : ∃ p, p ∈ (planarDualEdgeEquiv e).val := by
    induction (planarDualEdgeEquiv e).val using Sym2.ind with
    | _ p q => exact ⟨p, Sym2.mem_mk_left p q⟩
  have hi' := hi p hp
  have hj' := hj p hp
  have hPow : (2 : ℕ) ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hij
  unfold annulusInner annulusOuter at hi' hj'
  omega

private theorem harris_annulusStrip_local (n : ℕ) (j : Fin 4) :
    @MeasurableSet _ (TauCeti.Probability.blockSigma (fun e ω ↦ ω e) (harrisDualAnnulusBlock n))
      (harrisAnnulusStripEvent (annulusOuter n) (annulusInner n) j) := by
  have h := annulus_inner_pos n
  fin_cases j <;> apply harris_dualStrip_measurable <;> intro e he <;>
    change (∀ p ∈ (planarDualEdgeEquiv (planarDualEdgeEquiv.symm e)).val, _) <;>
    simp only [Equiv.apply_symm_apply] <;> intro x hx <;>
    have hRegion := he x hx <;> change _ ∧ _ ∧ _ ∧ _ at hRegion <;>
    omega

private theorem harris_four_lower_probability
    (A : Fin 4 → Set HarrisConfig) (hLower : ∀ j, IsLowerSet (A j))
    (hMeas : ∀ j, MeasurableSet (A j)) {ε : ℝ≥0∞}
    (hProb : ∀ j, ε ≤ gridGraphZ2.bondMeasure harrisHalf (A j)) :
    ε ^ 4 ≤ gridGraphZ2.bondMeasure harrisHalf (⋂ j, A j) := by
  classical
  let μ := gridGraphZ2.bondMeasure harrisHalf
  have hProd (s : Finset (Fin 4)) : ε ^ s.card ≤ μ (⋂ j ∈ s, A j) := by
    induction s using Finset.induction_on with
    | empty => simp [μ]
    | @insert j s hj ih =>
      have hLowerRest : IsLowerSet (⋂ i ∈ s, A i) :=
        isLowerSet_iInter fun i ↦ isLowerSet_iInter fun _ ↦ hLower i
      have hMeasRest : MeasurableSet (⋂ i ∈ s, A i) :=
        MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ hMeas i
      have hFKG := bernoulliProdMeasure_mul_le_inter_of_isLowerSet
        (fun _ : gridGraphZ2.edgeSet ↦ harrisHalf) (hLower j) hLowerRest (hMeas j) hMeasRest
      rw [← bernoulliHomMeasure_def gridGraphZ2.edgeSet harrisHalf,
        ← SimpleGraph.bondMeasure_def gridGraphZ2 harrisHalf] at hFKG
      rw [Finset.card_insert_of_notMem hj, Finset.set_biInter_insert, pow_succ']
      exact (mul_le_mul' (hProb j) ih).trans hFKG
  simpa [μ] using hProd Finset.univ

/-- Uniform positive probabilities of the four actual dual-open strip crossings at each
dyadic scale imply criticality at one half. -/
theorem harris_half_threshold_of_dyadic_strip_events {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hProb : ∀ n : ℕ, ∀ j : Fin 4,
      ε ≤ gridGraphZ2.bondMeasure harrisHalf
        (harrisAnnulusStripEvent (((2 : ℕ) ^ (n + 1) : ℕ) - 1) ((2 : ℕ) ^ n : ℕ) j))
    (x : Fin 2 → ℤ) : (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  let A (n : ℕ) := harrisAnnulusStripEvent (annulusOuter n) (annulusInner n)
  let J (n : ℕ) := ⋂ j, A n j
  have hLocal (n : ℕ) (j : Fin 4) :
      @MeasurableSet _ (TauCeti.Probability.blockSigma (fun e ω ↦ ω e) (harrisDualAnnulusBlock n)) (A n j) :=
    harris_annulusStrip_local n j
  have hLower (n : ℕ) (j : Fin 4) : IsLowerSet (A n j) := by
    fin_cases j <;> exact harris_dualStrip_isLowerSet _ _ _
  have hMeas (n : ℕ) (j : Fin 4) : MeasurableSet (A n j) :=
    (TauCeti.Probability.blockSigma_le (harrisDualAnnulusBlock n) (fun e _ ↦ measurable_pi_apply e)) _ (hLocal n j)
  have hJoint (n : ℕ) : ε ^ 4 ≤ gridGraphZ2.bondMeasure harrisHalf (J n) :=
    harris_four_lower_probability (A n) (hLower n) (hMeas n) (hProb n)
  have hZero := harris_square_bondTheta_half_eq_zero_of_closed_boundaries harrisDualAnnulusBlock J
    harris_dualAnnulus_blocks_disjoint (fun n ↦ MeasurableSet.iInter (hLocal n)) (pow_ne_zero 4 hε) hJoint ?_
  · exact harrisKesten_square_bondCritProb_eq_half_of_origin_nonpercolation hZero x
  · intro n ω hω
    have h : ∀ j, ω ∈ A n j := Set.mem_iInter.mp hω
    obtain ⟨_, hl₀, _, hl₁, L, hL⟩ := harris_dualStrip_walk (h 0)
    obtain ⟨_, hb₀, _, hb₁, B, hB⟩ := harris_dualStrip_walk (h 1)
    obtain ⟨_, he₀, _, he₁, E, hE⟩ := harris_dualStrip_walk (h 2)
    obtain ⟨_, ht₀, _, ht₁, T, hT⟩ := harris_dualStrip_walk (h 3)
    exact harris_finite_closed_boundary_of_dual_strip_crossings _ _
      (annulus_inner_pos n) (annulus_inner_le_outer n) L B E T
      hl₀ hl₁ hb₀ hb₁ he₀ he₁ ht₀ ht₁
      (fun p hp ↦ ⟨(hL p hp).1, (hL p hp).2.1⟩)
      (fun p hp ↦ ⟨(hB p hp).1, (hB p hp).2.1⟩)
      (fun p hp ↦ ⟨(hE p hp).1, (hE p hp).2.1⟩)
      (fun p hp ↦ ⟨(hT p hp).1, (hT p hp).2.1⟩)

end Coelestis.CriticalPhenomena
