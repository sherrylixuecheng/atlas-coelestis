import Coelestis.CriticalPhenomena.HarrisNonpercolation
import Coelestis.CriticalPhenomena.HarrisFiniteEnclosures
import Coelestis.CriticalPhenomena.BurtonKeane
import PaperLib.Probability.Percolation.PlanarDuality

/-!
# CP-17 · Amplifying a box hit to simultaneous primal and dual events

For critical square-lattice bond percolation, positive percolation probability
implies that an expanding square hits an infinite cluster with probability
tending to one. If four measurable, increasing, equiprobable events cover that
hit, all four and their four dual pullbacks occur together with probability
arbitrarily close to one. The same configuration drives both families. Only the
primal events need positive association. Duality supplies the second marginal.

This is the probability part of an arm criterion.

**Exterior arms (constructed here).** For the box `[-n, n]²` and an outward unit direction `d`,
`harrisArmDir n d` is the event that some box vertex `b` with `b + d` outside the box has its bond
to `b + d` open and `b + d` lies in an infinite open cluster of the bonds with both endpoints
outside the box. `harrisArm n i` uses the directions right, top, left, bottom. These events are
measurable and increasing, they cover the box hit (first-entrance argument on an open walk), and
they are equiprobable at every density (the quarter-turn `gridRotate90Iso` preserves the bond
measure and maps the arm in direction `d` to the arm in direction `R d`).
`harrisKesten_of_harrisArm_exclusion` therefore reduces CP-17 to one statement: joint
exclusion `P(harrisJoint (harrisArm n)) = 0` on arbitrarily large boxes.

**Not covered.** Joint exclusion itself. It needs Burton–Keane uniqueness of the infinite primal
cluster and, through duality at `p = 1/2`, of the infinite dual cluster (the case of infinitely
many clusters is still open in `BurtonKeane`), and a planar separation lemma: an open primal path
joining the left and right exterior arms separates the top and bottom dual arms. Note that the
dual arms in `harrisJoint` are arms of the dual configuration in PaperLib's dual coordinates,
whose box is offset by `(1/2, 1/2)` from the primal box. No unconditional nonpercolation or
threshold equality is claimed here.
-/

set_option autoImplicit false
namespace Coelestis.CriticalPhenomena

open Filter MeasureTheory ProbabilityTheory SimpleGraph Combinatorics.Grid
open scoped Topology

abbrev HarrisConfig := gridGraphZ2.edgeSet → Bool

noncomputable def harrisHalf : unitInterval := ⟨1 / 2, by norm_num⟩

noncomputable def harrisBoxHit (n : ℕ) : Set HarrisConfig :=
  {ω | ∃ v : ℤ × ℤ, v.1.natAbs ≤ n ∧ v.2.natAbs ≤ n ∧
    ω ∈ gridGraphZ2.bondInfClusterEvent v}

noncomputable def harrisJoint (A : Fin 4 → Set HarrisConfig) : Set HarrisConfig :=
  (⋂ i, A i) ∩ (planarDualConfigEquiv ⁻¹' (⋂ i, A i))

/-- An increasing exhaustion of the global infinite-cluster event by box hits. -/
theorem harrisBoxHit_tendsto (p : unitInterval)
    (hθ : 0 < gridGraphZ2.bondTheta p (0, 0)) :
    Tendsto (fun n => (gridGraphZ2.bondMeasure p).real (harrisBoxHit n)) atTop (𝓝 1) := by
  have hm : Monotone harrisBoxHit := by
    intro n m hnm ω hω
    obtain ⟨v, hx, hy, hv⟩ := hω
    exact ⟨v, hx.trans hnm, hy.trans hnm, hv⟩
  have he : (⋃ n, harrisBoxHit n) = gridGraphZ2.bondGlobalInfEvent := by
    ext ω
    rw [Set.mem_iUnion, gridGraphZ2.mem_bondGlobalInfEvent]
    constructor
    · rintro ⟨_, v, _, _, hv⟩
      exact ⟨v, (gridGraphZ2.mem_bondInfClusterEvent v ω).mp hv⟩
    · rintro ⟨v, hv⟩
      exact ⟨max v.1.natAbs v.2.natAbs, v, le_max_left _ _, le_max_right _ _,
        (gridGraphZ2.mem_bondInfClusterEvent v ω).mpr hv⟩
  have ht : Tendsto (fun n => (gridGraphZ2.bondMeasure p).real (harrisBoxHit n)) atTop
      (𝓝 ((gridGraphZ2.bondMeasure p).real (⋃ n, harrisBoxHit n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top (gridGraphZ2.bondMeasure p) (⋃ n, harrisBoxHit n))).comp
      (tendsto_measure_iUnion_atTop (μ := gridGraphZ2.bondMeasure p) hm)
  rwa [he, bondMeasure_real_bondGlobalInfEvent_eq_one_of_bondTheta_pos _ _ _ hθ] at ht

/-- A miss probability below δ⁴ for the box gives a joint miss probability below
8δ. No independence between primal and dual events is assumed. -/
theorem harrisJoint_lower {n : ℕ} {A : Fin 4 → Set HarrisConfig} {δ : ℝ} (hδ : 0 < δ)
    (hupper : ∀ i, IsUpperSet (A i)) (hopen : ∀ i, MeasurableSet (A i))
    (hsym : ∀ i, (gridGraphZ2.bondMeasure harrisHalf).real (A i) =
      (gridGraphZ2.bondMeasure harrisHalf).real (A 0))
    (hcover : harrisBoxHit n ⊆ ⋃ i, A i)
    (hhit : 1 - δ ^ 4 < (gridGraphZ2.bondMeasure harrisHalf).real (harrisBoxHit n)) :
    1 - 8 * δ < (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint A) := by
  let μ := gridGraphZ2.bondMeasure harrisHalf
  let B := ⋂ i, A i
  have hroot : (1 - μ.real (A 0)) ^ 4 ≤ 1 - μ.real (⋃ i, A i) := by
    have h := one_sub_pow_card_le_of_isUpperSet_of_measureReal_eq
      (fun _ : gridGraphZ2.edgeSet => harrisHalf) (Finset.univ : Finset (Fin 4))
      (A := A) (fun i _ => hupper i) (fun i _ => hopen i) (a := μ.real (A 0))
      (fun i _ => hsym i)
    simpa only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, Set.iUnion_true,
      μ, bondMeasure_def, bernoulliHomMeasure_def] using h
  have hside : 1 - μ.real (A 0) < δ := by
    have hmono := measureReal_mono (μ := μ) hcover
    change 1 - δ ^ 4 < μ.real (harrisBoxHit n) at hhit
    by_contra! h
    linarith [pow_le_pow_left₀ hδ.le h 4]
  have hB : 1 - 4 * δ < μ.real B := by
    have hb := one_sub_sum_le_measureReal_biInter μ (Finset.univ : Finset (Fin 4))
      (E := A) (fun i _ => hopen i)
    have he : ∀ i, μ.real (A i) = μ.real (A 0) := hsym
    have hsum : (∑ i : Fin 4, (1 - μ.real (A i))) = 4 * (1 - μ.real (A 0)) := by
      calc
        _ = ∑ _i : Fin 4, (1 - μ.real (A 0)) := Finset.sum_congr rfl fun i _ => by rw [he i]
        _ = _ := by simp [mul_sub]
    have hle : 1 - 4 * (1 - μ.real (A 0)) ≤ μ.real B := by
      rw [hsum] at hb
      simpa [B] using hb
    linarith
  have hm : MeasurableSet B := MeasurableSet.iInter hopen
  have hd : μ.real (planarDualConfigEquiv ⁻¹' B) = μ.real B := by
    have hs : unitInterval.symm harrisHalf = harrisHalf := by
      apply Subtype.ext
      change 1 - (1 / 2 : ℝ) = 1 / 2
      norm_num
    unfold μ
    rw [← map_measureReal_apply planarDualConfigEquiv.measurable hm,
      SimpleGraph.bondMeasure_def, map_planarDualConfigEquiv_bernoulliHomMeasure, hs]
  have hdm := planarDualConfigEquiv.measurable hm
  have hdiff := measureReal_inter_add_sdiff (μ := μ) (s := B) hdm
  have hle := measureReal_mono (μ := μ)
    (show B \ (planarDualConfigEquiv ⁻¹' B) ⊆ (planarDualConfigEquiv ⁻¹' B)ᶜ from
      fun _ h => h.2)
  rw [probReal_compl_eq_one_sub hdm, hd] at hle
  change 1 - 8 * δ < μ.real (B ∩ (planarDualConfigEquiv ⁻¹' B))
  linarith

/-- It suffices to exclude joint occurrence on arbitrarily large scales.
The geometric hypotheses are independent of the percolation probability. -/
theorem harrisKesten_of_arm_exclusion (A : ℕ → Fin 4 → Set HarrisConfig)
    (hupper : ∀ n i, IsUpperSet (A n i)) (hopen : ∀ n i, MeasurableSet (A n i))
    (hsym : ∀ n i, (gridGraphZ2.bondMeasure harrisHalf).real (A n i) =
      (gridGraphZ2.bondMeasure harrisHalf).real (A n 0))
    (hcover : ∀ n, harrisBoxHit n ⊆ ⋃ i, A n i)
    (hsep : ∃ᶠ n in atTop, (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint (A n)) = 0)
    (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta harrisHalf x = 0 ∧
      (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  have hz : gridGraphZ2.bondTheta harrisHalf (0, 0) = 0 := by
    refine le_antisymm ?_ (by rw [bondTheta_def]; exact measureReal_nonneg)
    by_contra! hθ
    have ht := (harrisBoxHit_tendsto harrisHalf hθ).eventually
      (lt_mem_nhds (show 1 - (1 / 8 : ℝ) ^ 4 < 1 by norm_num))
    obtain ⟨n, hn, hh⟩ := (hsep.and_eventually ht).exists
    have hpos := harrisJoint_lower (δ := 1 / 8) (by norm_num)
      (hupper n) (hopen n) (hsym n) (hcover n) hh
    rw [hn] at hpos
    norm_num at hpos
  have h0 : gridGraphZ2IsoIntLatticeTwo (0, 0) = (0 : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> rfl
  have ho : (intLatticeGraph 2).bondTheta harrisHalf 0 = 0 := by
    rw [← h0]
    exact (gridGraphZ2IsoIntLatticeTwo.bondTheta_eq harrisHalf (0, 0)).trans hz
  exact ⟨(bondTheta_intLatticeGraph_eq _ x).trans ho,
    harrisKesten_square_bondCritProb_eq_half_of_origin_nonpercolation ho x⟩

/-! ### Exterior arms of the box `[-n, n]²`

An arm in the outward direction `d` leaves a box vertex `b` through the open bond to
`b + d ∉ [-n, n]²` and continues to infinity by an open path with no vertex in the box. -/

/-- The square lattice with only the bonds having both endpoints outside `[-n, n]²`. -/
def harrisExtGraph (n : ℕ) : SimpleGraph (ℤ × ℤ) where
  Adj u v := gridGraphZ2.Adj u v ∧ u ∉ squareBox n ∧ v ∉ squareBox n
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun v h ↦ gridGraphZ2.loopless.irrefl v h.1⟩

theorem harrisExtGraph_le (n : ℕ) : harrisExtGraph n ≤ gridGraphZ2 := fun _ _ h ↦ h.1

/-- Restriction of a configuration to the bonds outside the box. -/
def harrisExtRestrict (n : ℕ) (ω : HarrisConfig) : (harrisExtGraph n).edgeSet → Bool :=
  fun e ↦ ω ⟨e.1, edgeSet_mono (harrisExtGraph_le n) e.2⟩

theorem measurable_harrisExtRestrict (n : ℕ) : Measurable (harrisExtRestrict n) :=
  Measurable.of_eval fun e ↦ measurable_pi_apply (⟨e.1, edgeSet_mono (harrisExtGraph_le n) e.2⟩ :
    gridGraphZ2.edgeSet)

theorem monotone_harrisExtRestrict (n : ℕ) : Monotone (harrisExtRestrict n) :=
  fun _ _ h ↦ Pi.le_def.mpr fun _ ↦ h _

/-- The open bonds of `ω` with both endpoints outside the box. -/
def harrisExtOpen (n : ℕ) (ω : HarrisConfig) : SimpleGraph (ℤ × ℤ) :=
  (harrisExtGraph n).bondOpenGraph (harrisExtRestrict n ω)

theorem harrisExtOpen_adj (n : ℕ) (ω : HarrisConfig) (u v : ℤ × ℤ) :
    (harrisExtOpen n ω).Adj u v ↔
      (gridGraphZ2.bondOpenGraph ω).Adj u v ∧ u ∉ squareBox n ∧ v ∉ squareBox n := by
  rw [harrisExtOpen, SimpleGraph.bondOpenGraph_adj, SimpleGraph.bondOpenGraph_adj]
  constructor
  · rintro ⟨⟨hadj, hu, hv⟩, hω⟩
    exact ⟨⟨hadj, hω⟩, hu, hv⟩
  · rintro ⟨⟨hadj, hω⟩, hu, hv⟩
    exact ⟨⟨hadj, hu, hv⟩, hω⟩

/-- Exit pairs in direction `d`: a box vertex and its neighbour `b + d` outside the box. -/
def harrisExitSet (n : ℕ) (d : ℤ × ℤ) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {q | q.1 ∈ squareBox n ∧ q.2 ∉ squareBox n ∧ q.2 = q.1 + d}

/-- The event of an exterior open arm leaving the box in direction `d`. -/
def harrisArmDir (n : ℕ) (d : ℤ × ℤ) : Set HarrisConfig :=
  ⋃ q ∈ harrisExitSet n d, ({ω : HarrisConfig | (gridGraphZ2.bondOpenGraph ω).Adj q.1 q.2} ∩
    harrisExtRestrict n ⁻¹' (harrisExtGraph n).bondInfClusterEvent q.2)

/-- The four outward directions, counterclockwise: right, top, left, bottom. -/
def harrisDir : Fin 4 → ℤ × ℤ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

/-- The four exterior arm events of the box `[-n, n]²` (right, top, left, bottom). -/
def harrisArm (n : ℕ) (i : Fin 4) : Set HarrisConfig :=
  harrisArmDir n (harrisDir i)

theorem mem_harrisArmDir (n : ℕ) (d : ℤ × ℤ) (ω : HarrisConfig) :
    ω ∈ harrisArmDir n d ↔ ∃ q ∈ harrisExitSet n d,
      (gridGraphZ2.bondOpenGraph ω).Adj q.1 q.2 ∧
        ((harrisExtGraph n).bondCluster (harrisExtRestrict n ω) q.2).Infinite := by
  simp only [harrisArmDir, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq,
    Set.mem_preimage, SimpleGraph.mem_bondInfClusterEvent, exists_prop]

theorem measurableSet_harrisOpenAdj (u v : ℤ × ℤ) :
    MeasurableSet {ω : HarrisConfig | (gridGraphZ2.bondOpenGraph ω).Adj u v} := by
  by_cases h : gridGraphZ2.Adj u v
  · simp only [SimpleGraph.bondOpenGraph_adj, h, exists_true_left]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
  · have hEmpty : {ω : HarrisConfig | (gridGraphZ2.bondOpenGraph ω).Adj u v} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω hω ↦ h (gridGraphZ2.bondOpenGraph_le ω hω)
    rw [hEmpty]
    exact MeasurableSet.empty

theorem measurableSet_harrisArmDir (n : ℕ) (d : ℤ × ℤ) : MeasurableSet (harrisArmDir n d) :=
  MeasurableSet.biUnion (Set.to_countable _) fun q _ ↦
    (measurableSet_harrisOpenAdj q.1 q.2).inter
      (((harrisExtGraph n).measurableSet_bondInfClusterEvent q.2).preimage
        (measurable_harrisExtRestrict n))

theorem isUpperSet_harrisArmDir (n : ℕ) (d : ℤ × ℤ) : IsUpperSet (harrisArmDir n d) :=
  isUpperSet_iUnion₂ fun q _ ↦ IsUpperSet.inter
    (fun _ _ hle hω ↦ gridGraphZ2.bondOpenGraph_mono hle hω)
    (((harrisExtGraph n).isUpperSet_bondInfClusterEvent q.2).preimage
      (monotone_harrisExtRestrict n))

theorem measurableSet_harrisArm (n : ℕ) (i : Fin 4) : MeasurableSet (harrisArm n i) :=
  measurableSet_harrisArmDir n (harrisDir i)

theorem isUpperSet_harrisArm (n : ℕ) (i : Fin 4) : IsUpperSet (harrisArm n i) :=
  isUpperSet_harrisArmDir n (harrisDir i)

/-! #### Covering the box hit by the four arms -/

/-- A box vertex with a lattice neighbour outside the box exits in one of the four directions. -/
theorem exists_harrisDir_of_adj {n : ℕ} {b u : ℤ × ℤ} (hb : b ∈ squareBox n)
    (hu : u ∉ squareBox n) (hadj : gridGraphZ2.Adj b u) :
    ∃ i, (b, u) ∈ harrisExitSet n (harrisDir i) := by
  obtain ⟨b1, b2⟩ := b
  obtain ⟨u1, u2⟩ := u
  have hb' : b1.natAbs ≤ n ∧ b2.natAbs ≤ n := hb
  have hu' : ¬ (u1.natAbs ≤ n ∧ u2.natAbs ≤ n) := hu
  have hadj' : (b1 - u1).natAbs + (b2 - u2).natAbs = 1 := hadj
  have hcase : (u1 = b1 + 1 ∧ u2 = b2) ∨ (u1 = b1 ∧ u2 = b2 + 1) ∨
      (u1 = b1 - 1 ∧ u2 = b2) ∨ (u1 = b1 ∧ u2 = b2 - 1) := by
    omega
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨0, hb, hu, ?_⟩
    show ((u1, u2) : ℤ × ℤ) = (b1, b2) + (1, 0)
    rw [Prod.mk_add_mk, h1, h2, add_zero]
  · refine ⟨1, hb, hu, ?_⟩
    show ((u1, u2) : ℤ × ℤ) = (b1, b2) + (0, 1)
    rw [Prod.mk_add_mk, h1, h2, add_zero]
  · refine ⟨2, hb, hu, ?_⟩
    show ((u1, u2) : ℤ × ℤ) = (b1, b2) + (-1, 0)
    rw [Prod.mk_add_mk, h1, h2, add_zero, sub_eq_add_neg]
  · refine ⟨3, hb, hu, ?_⟩
    show ((u1, u2) : ℤ × ℤ) = (b1, b2) + (0, -1)
    rw [Prod.mk_add_mk, h1, h2, add_zero, sub_eq_add_neg]

/-- **First entrance.** An open walk from outside the box to a box vertex passes through an open
exit bond `b — w`, and its starting point is joined to `w` outside the box. -/
theorem harris_exists_exit_of_walk {n : ℕ} {ω : HarrisConfig} :
    ∀ {u v : ℤ × ℤ}, (gridGraphZ2.bondOpenGraph ω).Walk u v → u ∉ squareBox n →
      v ∈ squareBox n → ∃ b w : ℤ × ℤ, b ∈ squareBox n ∧ w ∉ squareBox n ∧
        (gridGraphZ2.bondOpenGraph ω).Adj b w ∧ (harrisExtOpen n ω).Reachable w u := by
  intro u v p
  induction p with
  | nil => exact fun hu hv ↦ absurd hv hu
  | @cons x y z hxy p ih =>
    intro hx hz
    by_cases hy : y ∈ squareBox n
    · exact ⟨y, x, hy, hx, hxy.symm, SimpleGraph.Reachable.refl x⟩
    · obtain ⟨b, w, hb, hw, hbw, hreach⟩ := ih hy hz
      exact ⟨b, w, hb, hw, hbw,
        hreach.trans ((harrisExtOpen_adj n ω y x).mpr ⟨hxy.symm, hy, hx⟩).reachable⟩

/-- Open exit bonds of the box. -/
def harrisOpenExits (n : ℕ) (ω : HarrisConfig) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {q | q.1 ∈ squareBox n ∧ q.2 ∉ squareBox n ∧ (gridGraphZ2.bondOpenGraph ω).Adj q.1 q.2}

theorem harrisOpenExits_finite (n : ℕ) (ω : HarrisConfig) : (harrisOpenExits n ω).Finite := by
  refine ((squareBox_finite n).prod (squareBox_finite (n + 1))).subset ?_
  intro q hq
  obtain ⟨⟨hb1, hb2⟩, -, hqa⟩ := hq
  have hadj : (q.1.1 - q.2.1).natAbs + (q.1.2 - q.2.2).natAbs = 1 :=
    gridGraphZ2.bondOpenGraph_le ω hqa
  have hw1 : q.2.1.natAbs ≤ n + 1 := by omega
  have hw2 : q.2.2.natAbs ≤ n + 1 := by omega
  exact Set.mem_prod.mpr ⟨⟨hb1, hb2⟩, ⟨hw1, hw2⟩⟩

/-- **Covering.** If an infinite open cluster meets `[-n, n]²`, one of the four exterior arms
occurs. -/
theorem harrisBoxHit_subset_iUnion_harrisArm (n : ℕ) :
    harrisBoxHit n ⊆ ⋃ i, harrisArm n i := by
  rintro ω ⟨v, hv1, hv2, hv⟩
  have hvB : v ∈ squareBox n := ⟨hv1, hv2⟩
  rw [SimpleGraph.mem_bondInfClusterEvent] at hv
  by_contra hnot
  have hfin : ∀ q ∈ harrisOpenExits n ω,
      ((harrisExtGraph n).bondCluster (harrisExtRestrict n ω) q.2).Finite := by
    intro q hq
    rw [← Set.not_infinite]
    intro hinf
    obtain ⟨i, hi⟩ := exists_harrisDir_of_adj hq.1 hq.2.1 (gridGraphZ2.bondOpenGraph_le ω hq.2.2)
    exact hnot (Set.mem_iUnion.mpr ⟨i, (mem_harrisArmDir n (harrisDir i) ω).mpr
      ⟨q, hi, hq.2.2, hinf⟩⟩)
  have hsub : gridGraphZ2.bondCluster ω v \ squareBox n ⊆
      ⋃ q ∈ harrisOpenExits n ω, (harrisExtGraph n).bondCluster (harrisExtRestrict n ω) q.2 := by
    rintro u ⟨hu, huB⟩
    rw [SimpleGraph.mem_bondCluster] at hu
    obtain ⟨walk⟩ := hu.symm
    obtain ⟨b, w, hb, hw, hbw, hwu⟩ := harris_exists_exit_of_walk walk huB hvB
    exact Set.mem_biUnion (show ((b, w) : (ℤ × ℤ) × (ℤ × ℤ)) ∈ harrisOpenExits n ω from
      ⟨hb, hw, hbw⟩) hwu
  exact Set.Infinite.mono hsub (hv.sdiff (squareBox_finite n))
    ((harrisOpenExits_finite n ω).biUnion hfin)

/-! #### Rotation symmetry of the arm events -/

/-- Counterclockwise quarter-turn acting on bonds. -/
def harrisRotEdge (e : gridGraphZ2.edgeSet) : gridGraphZ2.edgeSet :=
  gridRotate90Iso.toHom.mapEdgeSet e

/-- The configuration pulled back along the quarter-turn: `ω' e = ω (R e)`. -/
def harrisRotConfig (ω : HarrisConfig) : HarrisConfig := fun e ↦ ω (harrisRotEdge e)

theorem harrisRotEdge_injective : Function.Injective harrisRotEdge :=
  Hom.mapEdgeSet.injective gridRotate90Iso.toHom gridRotate90Iso.injective

theorem measurable_harrisRotConfig : Measurable harrisRotConfig :=
  Measurable.of_eval fun e ↦ measurable_pi_apply (harrisRotEdge e)

/-- The quarter-turn preserves the bond percolation measure. -/
theorem map_harrisRotConfig (p : unitInterval) :
    (gridGraphZ2.bondMeasure p).map harrisRotConfig = gridGraphZ2.bondMeasure p := by
  rw [SimpleGraph.bondMeasure_def]
  exact map_precomp_bernoulliHomMeasure harrisRotEdge_injective p

theorem measureReal_harrisRotConfig_preimage (p : unitInterval) {A : Set HarrisConfig}
    (hA : MeasurableSet A) :
    (gridGraphZ2.bondMeasure p).real (harrisRotConfig ⁻¹' A) =
      (gridGraphZ2.bondMeasure p).real A := by
  rw [← map_measureReal_apply measurable_harrisRotConfig hA, map_harrisRotConfig]

theorem harrisRotEdge_mk (a b : ℤ × ℤ) (h : s(a, b) ∈ gridGraphZ2.edgeSet)
    (h' : s(gridRotate90Iso a, gridRotate90Iso b) ∈ gridGraphZ2.edgeSet) :
    harrisRotEdge ⟨s(a, b), h⟩ = ⟨s(gridRotate90Iso a, gridRotate90Iso b), h'⟩ :=
  Subtype.ext rfl

theorem harrisRot_open_adj (ω : HarrisConfig) (a b : ℤ × ℤ) :
    (gridGraphZ2.bondOpenGraph (harrisRotConfig ω)).Adj a b ↔
      (gridGraphZ2.bondOpenGraph ω).Adj (gridRotate90Iso a) (gridRotate90Iso b) := by
  rw [SimpleGraph.bondOpenGraph_adj, SimpleGraph.bondOpenGraph_adj]
  constructor
  · rintro ⟨hab, hω⟩
    have hab' : gridGraphZ2.Adj (gridRotate90Iso a) (gridRotate90Iso b) :=
      gridRotate90Iso.map_adj_iff.mpr hab
    exact ⟨hab', (congrArg ω (harrisRotEdge_mk a b (gridGraphZ2.mem_edgeSet.mpr hab)
      (gridGraphZ2.mem_edgeSet.mpr hab'))).symm.trans hω⟩
  · rintro ⟨hab', hω⟩
    have hab : gridGraphZ2.Adj a b := gridRotate90Iso.map_adj_iff.mp hab'
    exact ⟨hab, (congrArg ω (harrisRotEdge_mk a b (gridGraphZ2.mem_edgeSet.mpr hab)
      (gridGraphZ2.mem_edgeSet.mpr hab'))).trans hω⟩

theorem gridRotate90Iso_mem_squareBox_iff (n : ℕ) (a : ℤ × ℤ) :
    gridRotate90Iso a ∈ squareBox n ↔ a ∈ squareBox n := by
  show (-a.2).natAbs ≤ n ∧ a.1.natAbs ≤ n ↔ a.1.natAbs ≤ n ∧ a.2.natAbs ≤ n
  omega

theorem harrisRot_extOpen_adj (n : ℕ) (ω : HarrisConfig) (a b : ℤ × ℤ) :
    (harrisExtOpen n (harrisRotConfig ω)).Adj a b ↔
      (harrisExtOpen n ω).Adj (gridRotate90Iso a) (gridRotate90Iso b) := by
  rw [harrisExtOpen_adj, harrisExtOpen_adj, harrisRot_open_adj,
    gridRotate90Iso_mem_squareBox_iff, gridRotate90Iso_mem_squareBox_iff]

/-- The quarter-turn is an isomorphism between the exterior open graphs of `ω ∘ R` and `ω`. -/
def harrisRotExtIso (n : ℕ) (ω : HarrisConfig) :
    harrisExtOpen n (harrisRotConfig ω) ≃g harrisExtOpen n ω where
  toFun v := gridRotate90Iso v
  invFun v := gridRotate90Iso.symm v
  left_inv v := gridRotate90Iso.symm_apply_apply v
  right_inv v := gridRotate90Iso.apply_symm_apply v
  map_rel_iff' := fun {a b} ↦ (harrisRot_extOpen_adj n ω a b).symm

theorem harrisRot_extCluster_infinite_iff (n : ℕ) (ω : HarrisConfig) (a : ℤ × ℤ) :
    ((harrisExtGraph n).bondCluster (harrisExtRestrict n (harrisRotConfig ω)) a).Infinite ↔
      ((harrisExtGraph n).bondCluster (harrisExtRestrict n ω) (gridRotate90Iso a)).Infinite := by
  have hpre : (harrisExtGraph n).bondCluster (harrisExtRestrict n (harrisRotConfig ω)) a =
      gridRotate90Iso ⁻¹'
        (harrisExtGraph n).bondCluster (harrisExtRestrict n ω) (gridRotate90Iso a) := by
    ext w
    exact (Iso.reachable_iff (φ := harrisRotExtIso n ω)).symm
  have himg : gridRotate90Iso ''
      (harrisExtGraph n).bondCluster (harrisExtRestrict n (harrisRotConfig ω)) a =
      (harrisExtGraph n).bondCluster (harrisExtRestrict n ω) (gridRotate90Iso a) := by
    rw [hpre]
    exact Set.image_preimage_eq _ gridRotate90Iso.surjective
  rw [← himg, Set.infinite_image_iff gridRotate90Iso.injective.injOn]

theorem mem_harrisExitSet_rot (n : ℕ) (d : ℤ × ℤ) (q : (ℤ × ℤ) × (ℤ × ℤ)) :
    q ∈ harrisExitSet n (gridRotate90Iso d) ↔
      (gridRotate90Iso.symm q.1, gridRotate90Iso.symm q.2) ∈ harrisExitSet n d := by
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := q
  obtain ⟨d1, d2⟩ := d
  simp only [harrisExitSet, squareBox, Set.mem_setOf_eq, gridRotate90Iso_apply,
    gridRotate90Iso_symm_apply, Prod.mk_add_mk, Prod.mk.injEq]
  omega

/-- **Rotation covariance.** Pulling back along the quarter-turn maps the arm in direction `d`
to the arm in direction `R d`. -/
theorem harrisRotConfig_preimage_harrisArmDir (n : ℕ) (d : ℤ × ℤ) :
    harrisRotConfig ⁻¹' harrisArmDir n d = harrisArmDir n (gridRotate90Iso d) := by
  ext ω
  rw [Set.mem_preimage, mem_harrisArmDir, mem_harrisArmDir]
  constructor
  · rintro ⟨q, hq, hadj, hinf⟩
    refine ⟨(gridRotate90Iso q.1, gridRotate90Iso q.2), (mem_harrisExitSet_rot n d _).mpr ?_,
      (harrisRot_open_adj ω q.1 q.2).mp hadj,
      (harrisRot_extCluster_infinite_iff n ω q.2).mp hinf⟩
    simpa only [RelIso.symm_apply_apply] using hq
  · rintro ⟨q, hq, hadj, hinf⟩
    refine ⟨(gridRotate90Iso.symm q.1, gridRotate90Iso.symm q.2),
      (mem_harrisExitSet_rot n d q).mp hq, ?_, ?_⟩
    · simpa only [harrisRot_open_adj, RelIso.apply_symm_apply] using hadj
    · simpa only [harrisRot_extCluster_infinite_iff, RelIso.apply_symm_apply] using hinf

/-- **Equal arm probabilities.** The four exterior arm events are equiprobable at every density. -/
theorem bondMeasure_real_harrisArm_eq (p : unitInterval) (n : ℕ) (i : Fin 4) :
    (gridGraphZ2.bondMeasure p).real (harrisArm n i) =
      (gridGraphZ2.bondMeasure p).real (harrisArm n 0) := by
  have hrot : ∀ d, (gridGraphZ2.bondMeasure p).real (harrisArmDir n (gridRotate90Iso d)) =
      (gridGraphZ2.bondMeasure p).real (harrisArmDir n d) := fun d ↦ by
    rw [← harrisRotConfig_preimage_harrisArmDir,
      measureReal_harrisRotConfig_preimage p (measurableSet_harrisArmDir n d)]
  have h1 : harrisDir 1 = gridRotate90Iso (harrisDir 0) := by simp [harrisDir]
  have h2 : harrisDir 2 = gridRotate90Iso (harrisDir 1) := by simp [harrisDir]
  have h3 : harrisDir 3 = gridRotate90Iso (harrisDir 2) := by simp [harrisDir]
  have e1 : (gridGraphZ2.bondMeasure p).real (harrisArmDir n (harrisDir 1)) =
      (gridGraphZ2.bondMeasure p).real (harrisArmDir n (harrisDir 0)) := by
    rw [h1, hrot]
  have e2 : (gridGraphZ2.bondMeasure p).real (harrisArmDir n (harrisDir 2)) =
      (gridGraphZ2.bondMeasure p).real (harrisArmDir n (harrisDir 0)) := by
    rw [h2, hrot, e1]
  have e3 : (gridGraphZ2.bondMeasure p).real (harrisArmDir n (harrisDir 3)) =
      (gridGraphZ2.bondMeasure p).real (harrisArmDir n (harrisDir 0)) := by
    rw [h3, hrot, e2]
  fin_cases i
  · rfl
  · exact e1
  · exact e2
  · exact e3

/-- **Reduction of CP-17 to joint exclusion for the constructed arms.** If, on arbitrarily large
boxes, the four exterior primal arms and the four dual arms (pulled back by planar duality)
almost surely do not all occur, then `θ(1/2) = 0` and `p_c = 1/2`. -/
theorem harrisKesten_of_harrisArm_exclusion
    (hsep : ∃ᶠ n in atTop,
      (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint (harrisArm n)) = 0)
    (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta harrisHalf x = 0 ∧
      (intLatticeGraph 2).bondCritProb x = 1 / 2 :=
  harrisKesten_of_arm_exclusion harrisArm isUpperSet_harrisArm measurableSet_harrisArm
    (fun n i ↦ bondMeasure_real_harrisArm_eq harrisHalf n i)
    harrisBoxHit_subset_iUnion_harrisArm hsep x

end Coelestis.CriticalPhenomena
