import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CoelestisStatements.CriticalPhenomena.HarrisNonpercolation
import PaperLib.Probability.Percolation.GraphPercolation

/-!
# CP-48 · Toward Burton–Keane uniqueness: the number of infinite clusters is `0`, `1` or `∞` (part of CP-17)

The Burton–Keane theorem says that for Bernoulli bond percolation on the square lattice `ℤ²` at
any density `0 < p < 1`, there is almost surely at most one infinite open cluster. It is the
uniqueness input of Zhang's proof of Harris's theorem `θ(1/2) = 0` (see
`Coelestis.CriticalPhenomena.HarrisNonpercolation`).

**Setting.** Configurations are `ω : gridGraphZ2.edgeSet → Bool` under PaperLib's product
measure `gridGraphZ2.bondMeasure p`. Instead of a cardinal-valued count we use the events
`squareAtLeastInf k`: there are `k` vertices whose open clusters are infinite and pairwise
distinct (no two are joined by an open path). "Exactly `k` infinite clusters" is
`squareAtLeastInf k \ squareAtLeastInf (k + 1)`.

**Proved here.**

* *Measurability and translation invariance.* `measurableSet_squareAtLeastInf` and
  `squareShiftConfig_preimage_squareAtLeastInf`: each event `squareAtLeastInf k` is measurable and
  invariant under the horizontal lattice translations `squareEdgeShift n`.
* *Zero–one law and almost-sure constancy.* `squareAtLeastInf_real_eq_zero_or_one` (by the
  ergodicity theorem `square_bondMeasure_real_eq_zero_or_one_of_shift_invariant`) and
  `exists_squareAtLeastInf_real_eq`: there is `K : ℕ∞` with `P(squareAtLeastInf k) = 1` for
  `k ≤ K` and `= 0` for `k > K`; that is, the number of infinite clusters is almost surely the
  constant `K`.
* *Finite energy.* `pow_card_mul_measureReal_configOpenOn_le`: for a finite set `s` of
  coordinates and a measurable event `B`, `p ^ |s| · P(ω^s ∈ B) ≤ P(B)`, where `ω^s` opens every
  coordinate of `s` (`configOpenOn`). Proof: one coordinate at a time, using independence of the
  coordinate from the event `{setCoord ω i true ∈ B}`, which does not depend on it.
* *Merging inside a box (deterministic).* `configOpenOn_squareBoxEdges_not_mem_squareAtLeastInf_two`:
  if every infinite open cluster of `ω` meets the box `[-n, n]²`, then after opening every bond
  of the box there are no two distinct infinite clusters. The box becomes connected
  (`reachable_configOpenOn_squareBoxEdges`), and a cluster of the modified configuration that
  avoids the box is a cluster of `ω` (`reachable_of_reachable_configOpenOn_squareBoxEdges`).
* *Exclusion of `2 ≤ K < ∞`.* `squareAtLeastInf_real_eq_one_of_two`: for `p > 0`, if there are
  almost surely at least two infinite clusters then for every `k` there are almost surely at least
  `k`. Hence `squareAtLeastInf_two_real_eq_zero_or_forall_eq_one`: almost surely the number of
  infinite clusters is at most one, or almost surely it is infinite.

**Not covered (what remains for uniqueness).** The case `K = ∞` is not excluded here. It needs
the trifurcation argument of Burton and Keane, which uses `p < 1`:
1. *Local creation of a trifurcation.* If `P(squareAtLeastInf 3) = 1`, then for a large box some
   configuration of the box bonds (all bonds of three disjoint paths from the centre to three
   boundary points open, all other box bonds closed) makes the centre a trifurcation (a vertex
   whose removal splits its infinite cluster into exactly three infinite clusters) with
   positive probability. This needs the closed-bond analogue of the finite-energy bound above
   (factor `(1 - p) ^ m`, requiring `p < 1`) and an explicit construction of the three paths.
2. *Translation invariance of the trifurcation density.* `P(v is a trifurcation)` does not
   depend on `v`, so the expected number of trifurcations in `[-n, n]²` is `c · (2n + 1)²`
   with `c > 0`.
3. *Deterministic counting.* The number of trifurcations in a box is at most the number of
   boundary vertices of the box, `8n` for `n ≥ 1` (a forest/partition counting lemma).
   Together with 2 this is a contradiction for large `n`.

The theorem `P(squareAtLeastInf 2) = 0` for `0 < p < 1` is therefore **not** claimed here.
-/

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

open MeasureTheory ProbabilityTheory SimpleGraph Combinatorics.Grid
open scoped ENNReal

/-! ### Opening a set of coordinates and the finite-energy bound -/

open Classical in
/-- The configuration obtained from `ω` by opening every coordinate in `F`. -/
noncomputable def configOpenOn {ι : Type*} (F : Set ι) (ω : ι → Bool) : ι → Bool :=
  fun e ↦ if e ∈ F then true else ω e

theorem configOpenOn_of_mem {ι : Type*} {F : Set ι} {ω : ι → Bool} {e : ι} (he : e ∈ F) :
    configOpenOn F ω e = true := by
  sorry

theorem configOpenOn_of_notMem {ι : Type*} {F : Set ι} {ω : ι → Bool} {e : ι} (he : e ∉ F) :
    configOpenOn F ω e = ω e := by
  sorry

/-- Opening coordinates can only open bonds. -/
theorem le_configOpenOn {ι : Type*} (F : Set ι) (ω : ι → Bool) : ω ≤ configOpenOn F ω := by
  sorry

/-- Opening no coordinate changes nothing. -/
theorem configOpenOn_empty {ι : Type*} : configOpenOn (∅ : Set ι) = id := by
  sorry

/-- Opening `insert a s` is opening `s` and then the coordinate `a`. -/
theorem configOpenOn_insert {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ω : ι → Bool) :
    configOpenOn ((insert a s : Finset ι) : Set ι) ω =
      setCoord (configOpenOn (s : Set ι) ω) a true := by
  sorry

/-- Updating coordinate `i` is measurable for the σ-algebra of the other coordinates. -/
theorem measurable_comap_compl_setCoord_bk {ι : Type*} (i : ι) (b : Bool) :
    Measurable[MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi,
      MeasurableSpace.pi] (fun ω : ι → Bool ↦ setCoord ω i b) := by
  sorry

/-- The event "coordinate `i` is open" is measurable for the σ-algebra of coordinate `i`. -/
theorem measurableSet_comap_singleton_eval_true_bk {ι : Type*} (i : ι) :
    MeasurableSet[MeasurableSpace.comap ({i} : Set ι).domRestrict MeasurableSpace.pi]
      {ω : ι → Bool | ω i = true} := by
  sorry

/-- **Single-coordinate finite energy.** For a measurable event `B`,
`p_i · P(setCoord ω i true ∈ B) ≤ P(B)`. -/
theorem mul_measureReal_setCoord_true_le {ι : Type*} (p : ι → unitInterval)
    {B : Set (ι → Bool)} (hB : MeasurableSet B) (i : ι) :
    (p i : ℝ) * (bernoulliProdMeasure p).real {ω | setCoord ω i true ∈ B} ≤
      (bernoulliProdMeasure p).real B := by
  sorry

/-- **Finite energy.** Opening a finite set `s` of coordinates costs at most a factor `p ^ |s|`:
`p ^ |s| · P(configOpenOn s ω ∈ B) ≤ P(B)` for every measurable event `B`. -/
theorem pow_card_mul_measureReal_configOpenOn_le {ι : Type*} (p : unitInterval) (s : Finset ι)
    {B : Set (ι → Bool)} (hB : MeasurableSet B) :
    (p : ℝ) ^ s.card * (bernoulliHomMeasure ι p).real (configOpenOn (s : Set ι) ⁻¹' B) ≤
      (bernoulliHomMeasure ι p).real B := by
  sorry

/-- **Finite energy for a finite set of coordinates.** -/
theorem pow_mul_measureReal_configOpenOn_le_of_finite {ι : Type*} (p : unitInterval)
    {F : Set ι} (hF : F.Finite) {B : Set (ι → Bool)} (hB : MeasurableSet B) :
    (p : ℝ) ^ hF.toFinset.card * (bernoulliHomMeasure ι p).real (configOpenOn F ⁻¹' B) ≤
      (bernoulliHomMeasure ι p).real B := by
  sorry

/-! ### Boxes and their bonds -/

/-- The box `[-n, n]²` of the square lattice. -/
def squareBox (n : ℕ) : Set (ℤ × ℤ) := {v | v.1.natAbs ≤ n ∧ v.2.natAbs ≤ n}

theorem squareBox_finite (n : ℕ) : (squareBox n).Finite := by
  sorry

/-- The bonds with both endpoints in the box `[-n, n]²`. -/
def squareBoxEdges (n : ℕ) : Set gridGraphZ2.edgeSet :=
  {e | ∀ x ∈ (e : Sym2 (ℤ × ℤ)), x ∈ squareBox n}

theorem squareBoxEdges_finite (n : ℕ) : (squareBoxEdges n).Finite := by
  sorry

/-- After opening the box bonds, two adjacent box vertices are joined by an open bond. -/
theorem adj_configOpenOn_squareBoxEdges {n : ℕ} {ω : gridGraphZ2.edgeSet → Bool}
    {u v : ℤ × ℤ} (hu : u ∈ squareBox n) (hv : v ∈ squareBox n) (hadj : gridGraphZ2.Adj u v) :
    (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Adj u v := by
  sorry

/-- After opening the box bonds, every box vertex at `ℓ¹`-norm `m` is joined to the origin. -/
theorem reachable_origin_configOpenOn_squareBoxEdges (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool)
    (m : ℕ) : ∀ v ∈ squareBox n, v.1.natAbs + v.2.natAbs = m →
      (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Reachable (0, 0) v := by
  sorry

/-- **The opened box is connected.** -/
theorem reachable_configOpenOn_squareBoxEdges {n : ℕ} {ω : gridGraphZ2.edgeSet → Bool}
    {u w : ℤ × ℤ} (hu : u ∈ squareBox n) (hw : w ∈ squareBox n) :
    (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Reachable u w := by
  sorry

/-- **Clusters avoiding the box are unchanged.** If the open cluster of `v` after opening the box
bonds contains no box vertex, every open path from `v` in the modified configuration is already
open in `ω`. -/
theorem reachable_of_reachable_configOpenOn_squareBoxEdges {n : ℕ}
    {ω : gridGraphZ2.edgeSet → Bool} {v : ℤ × ℤ}
    (havoid : ∀ u ∈ squareBox n,
      ¬ (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Reachable v u)
    {w : ℤ × ℤ}
    (hw : (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Reachable v w) :
    (gridGraphZ2.bondOpenGraph ω).Reachable v w := by
  sorry

/-! ### Events "at least `k` infinite clusters" -/

/-- The event that there are at least `k` distinct infinite open clusters: `k` vertices with
infinite open clusters, no two joined by an open path. -/
def squareAtLeastInf (k : ℕ) : Set (gridGraphZ2.edgeSet → Bool) :=
  {ω | ∃ v : Fin k → ℤ × ℤ, (∀ i, (gridGraphZ2.bondCluster ω (v i)).Infinite) ∧
    ∀ i j, i ≠ j → ¬ (gridGraphZ2.bondOpenGraph ω).Reachable (v i) (v j)}

theorem squareAtLeastInf_zero : squareAtLeastInf 0 = Set.univ := by
  sorry

/-- The events decrease in `k`. -/
theorem squareAtLeastInf_anti {j k : ℕ} (hjk : j ≤ k) :
    squareAtLeastInf k ⊆ squareAtLeastInf j := by
  sorry

theorem measurableSet_squareAtLeastInf (k : ℕ) : MeasurableSet (squareAtLeastInf k) := by
  sorry

/-- An infinite cluster not joined to any of `j` distinct infinite clusters gives `j + 1`. -/
theorem mem_squareAtLeastInf_succ_of_not_reachable {j : ℕ} {ω : gridGraphZ2.edgeSet → Bool}
    {v : ℤ × ℤ} {w : Fin j → ℤ × ℤ} (hv : (gridGraphZ2.bondCluster ω v).Infinite)
    (hvw : ∀ i, ¬ (gridGraphZ2.bondOpenGraph ω).Reachable v (w i))
    (hwinf : ∀ i, (gridGraphZ2.bondCluster ω (w i)).Infinite)
    (hwsep : ∀ i i', i ≠ i' → ¬ (gridGraphZ2.bondOpenGraph ω).Reachable (w i) (w i')) :
    ω ∈ squareAtLeastInf (j + 1) := by
  sorry

/-! ### Translation invariance and the zero–one law -/

/-- The lattice vector `(n, 0)`. -/
def squareShiftVec (n : ℕ) : ℤ × ℤ := ((n : ℤ), 0)

/-- The configuration translated by `squareEdgeShift n`. -/
def squareShiftConfig (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool) : gridGraphZ2.edgeSet → Bool :=
  fun e ↦ ω (squareEdgeShift n e)

theorem squareEdgeShift_mk (n : ℕ) (a b : ℤ × ℤ) (h : s(a, b) ∈ gridGraphZ2.edgeSet)
    (h' : s(a + squareShiftVec n, b + squareShiftVec n) ∈ gridGraphZ2.edgeSet) :
    squareEdgeShift n ⟨s(a, b), h⟩ = ⟨s(a + squareShiftVec n, b + squareShiftVec n), h'⟩ := by
  sorry

theorem gridGraphZ2_adj_add_iff (t u v : ℤ × ℤ) :
    gridGraphZ2.Adj (u + t) (v + t) ↔ gridGraphZ2.Adj u v := by
  sorry

theorem bondOpenGraph_squareShiftConfig_adj (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool)
    (a b : ℤ × ℤ) :
    (gridGraphZ2.bondOpenGraph (squareShiftConfig n ω)).Adj a b ↔
      (gridGraphZ2.bondOpenGraph ω).Adj (a + squareShiftVec n) (b + squareShiftVec n) := by
  sorry

/-- Translation is an isomorphism from the open graph of the translated configuration to the
open graph of `ω`. -/
def squareShiftOpenIso (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool) :
    gridGraphZ2.bondOpenGraph (squareShiftConfig n ω) ≃g gridGraphZ2.bondOpenGraph ω where
  toFun v := v + squareShiftVec n
  invFun v := v - squareShiftVec n
  left_inv v := add_sub_cancel_right v _
  right_inv v := sub_add_cancel v _
  map_rel_iff' := fun {a b} ↦ (bondOpenGraph_squareShiftConfig_adj n ω a b).symm

theorem reachable_squareShiftConfig_iff (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool)
    (u v : ℤ × ℤ) :
    (gridGraphZ2.bondOpenGraph (squareShiftConfig n ω)).Reachable u v ↔
      (gridGraphZ2.bondOpenGraph ω).Reachable (u + squareShiftVec n) (v + squareShiftVec n) := by
  sorry

theorem bondCluster_squareShiftConfig_infinite_iff (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool)
    (v : ℤ × ℤ) :
    (gridGraphZ2.bondCluster (squareShiftConfig n ω) v).Infinite ↔
      (gridGraphZ2.bondCluster ω (v + squareShiftVec n)).Infinite := by
  sorry

/-- **Translation invariance.** Each event `squareAtLeastInf k` is invariant under the
horizontal lattice translations. -/
theorem squareShiftConfig_preimage_squareAtLeastInf (n k : ℕ) :
    squareShiftConfig n ⁻¹' squareAtLeastInf k = squareAtLeastInf k := by
  sorry

/-- **Zero–one law for the number of infinite clusters.** -/
theorem squareAtLeastInf_real_eq_zero_or_one (p : unitInterval) (k : ℕ) :
    (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 0 ∨
      (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1 := by
  sorry

/-- **The number of infinite clusters is almost surely constant.** There is `K : ℕ∞` such that
there are almost surely at least `k` infinite clusters for `k ≤ K` and almost surely fewer than
`k` for `k > K`. -/
theorem exists_squareAtLeastInf_real_eq (p : unitInterval) :
    ∃ K : ℕ∞, ∀ k : ℕ,
      ((k : ℕ∞) ≤ K → (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1) ∧
      (K < (k : ℕ∞) → (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 0) := by
  sorry

/-! ### Excluding finitely many clusters other than `0` and `1` -/

/-- The event that every infinite open cluster meets the box `[-n, n]²`. -/
def squareInfMeetBox (n : ℕ) : Set (gridGraphZ2.edgeSet → Bool) :=
  ⋂ v : ℤ × ℤ, ((gridGraphZ2.bondInfClusterEvent v)ᶜ ∪
    ⋃ u ∈ squareBox n, gridGraphZ2.bondConnEvent v u)

theorem mem_squareInfMeetBox (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool) :
    ω ∈ squareInfMeetBox n ↔ ∀ v : ℤ × ℤ, (gridGraphZ2.bondCluster ω v).Infinite →
      ∃ u ∈ squareBox n, (gridGraphZ2.bondOpenGraph ω).Reachable v u := by
  sorry

theorem measurableSet_squareInfMeetBox (n : ℕ) : MeasurableSet (squareInfMeetBox n) := by
  sorry

/-- **Finitely many infinite clusters all meet some box.** -/
theorem exists_mem_squareInfMeetBox_of_not_mem {k : ℕ} {ω : gridGraphZ2.edgeSet → Bool}
    (hω : ω ∉ squareAtLeastInf k) : ∃ n : ℕ, ω ∈ squareInfMeetBox n := by
  sorry

/-- **Merging in a box.** If every infinite open cluster of `ω` meets the box `[-n, n]²`, then
after opening every bond of the box there are no two distinct infinite open clusters. -/
theorem configOpenOn_squareBoxEdges_not_mem_squareAtLeastInf_two {n : ℕ}
    {ω : gridGraphZ2.edgeSet → Bool}
    (hmeet : ∀ v : ℤ × ℤ, (gridGraphZ2.bondCluster ω v).Infinite →
      ∃ u ∈ squareBox n, (gridGraphZ2.bondOpenGraph ω).Reachable v u) :
    configOpenOn (squareBoxEdges n) ω ∉ squareAtLeastInf 2 := by
  sorry

/-- **Two infinite clusters force infinitely many.** For `p > 0`, if there are almost surely at
least two infinite open clusters, then for every `k` there are almost surely at least `k`. -/
theorem squareAtLeastInf_real_eq_one_of_two (p : unitInterval) (hp : 0 < (p : ℝ))
    (h2 : (gridGraphZ2.bondMeasure p).real (squareAtLeastInf 2) = 1) (k : ℕ) :
    (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1 := by
  sorry

/-- **The number of infinite clusters is `0`, `1` or `∞`.** For `p > 0`, either almost surely
there are no two distinct infinite open clusters, or almost surely there are infinitely many. -/
theorem squareAtLeastInf_two_real_eq_zero_or_forall_eq_one (p : unitInterval)
    (hp : 0 < (p : ℝ)) :
    (gridGraphZ2.bondMeasure p).real (squareAtLeastInf 2) = 0 ∨
      ∀ k : ℕ, (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1 := by
  sorry

end Coelestis.CriticalPhenomena
