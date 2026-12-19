import PaperLib.Probability.Percolation.KestenSupercritical
import CoelestisStatements.CriticalPhenomena.BurtonKeane
import PaperLib.Probability.Percolation.PlanarPeierls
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
  sorry

/-- A miss probability below δ⁴ for the box gives a joint miss probability below
8δ. No independence between primal and dual events is assumed. -/
theorem harrisJoint_lower {n : ℕ} {A : Fin 4 → Set HarrisConfig} {δ : ℝ} (hδ : 0 < δ)
    (hupper : ∀ i, IsUpperSet (A i)) (hopen : ∀ i, MeasurableSet (A i))
    (hsym : ∀ i, (gridGraphZ2.bondMeasure harrisHalf).real (A i) =
      (gridGraphZ2.bondMeasure harrisHalf).real (A 0))
    (hcover : harrisBoxHit n ⊆ ⋃ i, A i)
    (hhit : 1 - δ ^ 4 < (gridGraphZ2.bondMeasure harrisHalf).real (harrisBoxHit n)) :
    1 - 8 * δ < (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint A) := by
  sorry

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
  sorry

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

theorem measurable_harrisExtRestrict (n : ℕ) : Measurable (harrisExtRestrict n) := by
  sorry

theorem monotone_harrisExtRestrict (n : ℕ) : Monotone (harrisExtRestrict n) := by
  sorry

/-- The open bonds of `ω` with both endpoints outside the box. -/
def harrisExtOpen (n : ℕ) (ω : HarrisConfig) : SimpleGraph (ℤ × ℤ) :=
  (harrisExtGraph n).bondOpenGraph (harrisExtRestrict n ω)

theorem harrisExtOpen_adj (n : ℕ) (ω : HarrisConfig) (u v : ℤ × ℤ) :
    (harrisExtOpen n ω).Adj u v ↔
      (gridGraphZ2.bondOpenGraph ω).Adj u v ∧ u ∉ squareBox n ∧ v ∉ squareBox n := by
  sorry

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
  sorry

theorem measurableSet_harrisOpenAdj (u v : ℤ × ℤ) :
    MeasurableSet {ω : HarrisConfig | (gridGraphZ2.bondOpenGraph ω).Adj u v} := by
  sorry

theorem measurableSet_harrisArmDir (n : ℕ) (d : ℤ × ℤ) : MeasurableSet (harrisArmDir n d) := by
  sorry

theorem isUpperSet_harrisArmDir (n : ℕ) (d : ℤ × ℤ) : IsUpperSet (harrisArmDir n d) := by
  sorry

theorem measurableSet_harrisArm (n : ℕ) (i : Fin 4) : MeasurableSet (harrisArm n i) := by
  sorry

theorem isUpperSet_harrisArm (n : ℕ) (i : Fin 4) : IsUpperSet (harrisArm n i) := by
  sorry

/-! #### Covering the box hit by the four arms -/

/-- A box vertex with a lattice neighbour outside the box exits in one of the four directions. -/
theorem exists_harrisDir_of_adj {n : ℕ} {b u : ℤ × ℤ} (hb : b ∈ squareBox n)
    (hu : u ∉ squareBox n) (hadj : gridGraphZ2.Adj b u) :
    ∃ i, (b, u) ∈ harrisExitSet n (harrisDir i) := by
  sorry

/-- **First entrance.** An open walk from outside the box to a box vertex passes through an open
exit bond `b — w`, and its starting point is joined to `w` outside the box. -/
theorem harris_exists_exit_of_walk {n : ℕ} {ω : HarrisConfig} :
    ∀ {u v : ℤ × ℤ}, (gridGraphZ2.bondOpenGraph ω).Walk u v → u ∉ squareBox n →
      v ∈ squareBox n → ∃ b w : ℤ × ℤ, b ∈ squareBox n ∧ w ∉ squareBox n ∧
        (gridGraphZ2.bondOpenGraph ω).Adj b w ∧ (harrisExtOpen n ω).Reachable w u := by
  sorry

/-- Open exit bonds of the box. -/
def harrisOpenExits (n : ℕ) (ω : HarrisConfig) : Set ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {q | q.1 ∈ squareBox n ∧ q.2 ∉ squareBox n ∧ (gridGraphZ2.bondOpenGraph ω).Adj q.1 q.2}

theorem harrisOpenExits_finite (n : ℕ) (ω : HarrisConfig) : (harrisOpenExits n ω).Finite := by
  sorry

/-- **Covering.** If an infinite open cluster meets `[-n, n]²`, one of the four exterior arms
occurs. -/
theorem harrisBoxHit_subset_iUnion_harrisArm (n : ℕ) :
    harrisBoxHit n ⊆ ⋃ i, harrisArm n i := by
  sorry

/-! #### Rotation symmetry of the arm events -/

/-- Counterclockwise quarter-turn acting on bonds. -/
def harrisRotEdge (e : gridGraphZ2.edgeSet) : gridGraphZ2.edgeSet :=
  gridRotate90Iso.toHom.mapEdgeSet e

/-- The configuration pulled back along the quarter-turn: `ω' e = ω (R e)`. -/
def harrisRotConfig (ω : HarrisConfig) : HarrisConfig := fun e ↦ ω (harrisRotEdge e)

theorem harrisRotEdge_injective : Function.Injective harrisRotEdge := by
  sorry

theorem measurable_harrisRotConfig : Measurable harrisRotConfig := by
  sorry

/-- The quarter-turn preserves the bond percolation measure. -/
theorem map_harrisRotConfig (p : unitInterval) :
    (gridGraphZ2.bondMeasure p).map harrisRotConfig = gridGraphZ2.bondMeasure p := by
  sorry

theorem measureReal_harrisRotConfig_preimage (p : unitInterval) {A : Set HarrisConfig}
    (hA : MeasurableSet A) :
    (gridGraphZ2.bondMeasure p).real (harrisRotConfig ⁻¹' A) =
      (gridGraphZ2.bondMeasure p).real A := by
  sorry

theorem harrisRotEdge_mk (a b : ℤ × ℤ) (h : s(a, b) ∈ gridGraphZ2.edgeSet)
    (h' : s(gridRotate90Iso a, gridRotate90Iso b) ∈ gridGraphZ2.edgeSet) :
    harrisRotEdge ⟨s(a, b), h⟩ = ⟨s(gridRotate90Iso a, gridRotate90Iso b), h'⟩ := by
  sorry

theorem harrisRot_open_adj (ω : HarrisConfig) (a b : ℤ × ℤ) :
    (gridGraphZ2.bondOpenGraph (harrisRotConfig ω)).Adj a b ↔
      (gridGraphZ2.bondOpenGraph ω).Adj (gridRotate90Iso a) (gridRotate90Iso b) := by
  sorry

theorem gridRotate90Iso_mem_squareBox_iff (n : ℕ) (a : ℤ × ℤ) :
    gridRotate90Iso a ∈ squareBox n ↔ a ∈ squareBox n := by
  sorry

theorem harrisRot_extOpen_adj (n : ℕ) (ω : HarrisConfig) (a b : ℤ × ℤ) :
    (harrisExtOpen n (harrisRotConfig ω)).Adj a b ↔
      (harrisExtOpen n ω).Adj (gridRotate90Iso a) (gridRotate90Iso b) := by
  sorry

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
  sorry

theorem mem_harrisExitSet_rot (n : ℕ) (d : ℤ × ℤ) (q : (ℤ × ℤ) × (ℤ × ℤ)) :
    q ∈ harrisExitSet n (gridRotate90Iso d) ↔
      (gridRotate90Iso.symm q.1, gridRotate90Iso.symm q.2) ∈ harrisExitSet n d := by
  sorry

/-- **Rotation covariance.** Pulling back along the quarter-turn maps the arm in direction `d`
to the arm in direction `R d`. -/
theorem harrisRotConfig_preimage_harrisArmDir (n : ℕ) (d : ℤ × ℤ) :
    harrisRotConfig ⁻¹' harrisArmDir n d = harrisArmDir n (gridRotate90Iso d) := by
  sorry

/-- **Equal arm probabilities.** The four exterior arm events are equiprobable at every density. -/
theorem bondMeasure_real_harrisArm_eq (p : unitInterval) (n : ℕ) (i : Fin 4) :
    (gridGraphZ2.bondMeasure p).real (harrisArm n i) =
      (gridGraphZ2.bondMeasure p).real (harrisArm n 0) := by
  sorry

/-- **Reduction of CP-17 to joint exclusion for the constructed arms.** If, on arbitrarily large
boxes, the four exterior primal arms and the four dual arms (pulled back by planar duality)
almost surely do not all occur, then `θ(1/2) = 0` and `p_c = 1/2`. -/
theorem harrisKesten_of_harrisArm_exclusion
    (hsep : ∃ᶠ n in atTop,
      (gridGraphZ2.bondMeasure harrisHalf).real (harrisJoint (harrisArm n)) = 0)
    (x : Fin 2 → ℤ) :
    (intLatticeGraph 2).bondTheta harrisHalf x = 0 ∧
      (intLatticeGraph 2).bondCritProb x = 1 / 2 := by
  sorry

end Coelestis.CriticalPhenomena
