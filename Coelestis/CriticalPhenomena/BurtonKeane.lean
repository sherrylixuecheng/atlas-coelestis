import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Coelestis.CriticalPhenomena.HarrisNonpercolation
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
  simp [configOpenOn, he]

theorem configOpenOn_of_notMem {ι : Type*} {F : Set ι} {ω : ι → Bool} {e : ι} (he : e ∉ F) :
    configOpenOn F ω e = ω e := by
  simp [configOpenOn, he]

/-- Opening coordinates can only open bonds. -/
theorem le_configOpenOn {ι : Type*} (F : Set ι) (ω : ι → Bool) : ω ≤ configOpenOn F ω := by
  intro e
  by_cases he : e ∈ F
  · rw [configOpenOn_of_mem he]
    exact Bool.le_true _
  · rw [configOpenOn_of_notMem he]

/-- Opening no coordinate changes nothing. -/
theorem configOpenOn_empty {ι : Type*} : configOpenOn (∅ : Set ι) = id := by
  funext ω e
  simp [configOpenOn]

/-- Opening `insert a s` is opening `s` and then the coordinate `a`. -/
theorem configOpenOn_insert {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ω : ι → Bool) :
    configOpenOn ((insert a s : Finset ι) : Set ι) ω =
      setCoord (configOpenOn (s : Set ι) ω) a true := by
  funext e
  by_cases hea : e = a
  · rw [hea, setCoord_same,
      configOpenOn_of_mem (Finset.mem_coe.mpr (Finset.mem_insert_self a s))]
  · rw [setCoord_of_ne _ true hea]
    by_cases hes : e ∈ s
    · rw [configOpenOn_of_mem (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hes)),
        configOpenOn_of_mem (Finset.mem_coe.mpr hes)]
    · have hins : e ∉ ((insert a s : Finset ι) : Set ι) := by
        rw [Finset.mem_coe, Finset.mem_insert]
        exact fun h ↦ h.elim hea hes
      rw [configOpenOn_of_notMem hins, configOpenOn_of_notMem (mt Finset.mem_coe.mp hes)]

/-- Updating coordinate `i` is measurable for the σ-algebra of the other coordinates. -/
theorem measurable_comap_compl_setCoord_bk {ι : Type*} (i : ι) (b : Bool) :
    Measurable[MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi,
      MeasurableSpace.pi] (fun ω : ι → Bool ↦ setCoord ω i b) := by
  refine @Measurable.of_eval (ι → Bool) _ _
    (MeasurableSpace.comap ({i}ᶜ : Set ι).domRestrict MeasurableSpace.pi) _ _ fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simpa only [setCoord_same] using measurable_const
  · have hmem : j ∈ ({i}ᶜ : Set ι) := hji
    have heq : (fun ω : ι → Bool ↦ setCoord ω i b j) =
        (fun η : ({i}ᶜ : Set ι) → Bool ↦ η ⟨j, hmem⟩) ∘ ({i}ᶜ : Set ι).domRestrict := by
      ext ω; exact setCoord_of_ne ω b hji
    rw [heq]
    exact (measurable_pi_apply (⟨j, hmem⟩ : ({i}ᶜ : Set ι))).comp (Measurable.of_comap_le le_rfl)

/-- The event "coordinate `i` is open" is measurable for the σ-algebra of coordinate `i`. -/
theorem measurableSet_comap_singleton_eval_true_bk {ι : Type*} (i : ι) :
    MeasurableSet[MeasurableSpace.comap ({i} : Set ι).domRestrict MeasurableSpace.pi]
      {ω : ι → Bool | ω i = true} :=
  ⟨(fun η : ({i} : Set ι) → Bool ↦ η ⟨i, rfl⟩) ⁻¹' {true},
    (measurableSet_singleton true).preimage (measurable_pi_apply _), rfl⟩

/-- **Single-coordinate finite energy.** For a measurable event `B`,
`p_i · P(setCoord ω i true ∈ B) ≤ P(B)`. -/
theorem mul_measureReal_setCoord_true_le {ι : Type*} (p : ι → unitInterval)
    {B : Set (ι → Bool)} (hB : MeasurableSet B) (i : ι) :
    (p i : ℝ) * (bernoulliProdMeasure p).real {ω | setCoord ω i true ∈ B} ≤
      (bernoulliProdMeasure p).real B := by
  have hind : IndepSet {ω : ι → Bool | setCoord ω i true ∈ B} {ω | ω i = true}
      (bernoulliProdMeasure p) :=
    (indep_comap_domRestrict_bernoulliProdMeasure p
      (disjoint_compl_left : Disjoint ({i}ᶜ : Set ι) {i})).indepSet_of_measurableSet
      (measurable_comap_compl_setCoord_bk i true hB) (measurableSet_comap_singleton_eval_true_bk i)
  have hsub : {ω : ι → Bool | setCoord ω i true ∈ B} ∩ {ω | ω i = true} ⊆ B := by
    rintro ω ⟨hω, hωi⟩
    have hωi' : ω i = true := hωi
    have hfix : setCoord ω i true = ω := by rw [← hωi', setCoord_self]
    rw [← hfix]
    exact hω
  have heq : (bernoulliProdMeasure p).real
      ({ω : ι → Bool | setCoord ω i true ∈ B} ∩ {ω | ω i = true}) =
      (p i : ℝ) * (bernoulliProdMeasure p).real {ω | setCoord ω i true ∈ B} := by
    rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def, bernoulliProdMeasure_real_eval_true, mul_comm]
  rw [← heq]
  exact measureReal_mono hsub

/-- **Finite energy.** Opening a finite set `s` of coordinates costs at most a factor `p ^ |s|`:
`p ^ |s| · P(configOpenOn s ω ∈ B) ≤ P(B)` for every measurable event `B`. -/
theorem pow_card_mul_measureReal_configOpenOn_le {ι : Type*} (p : unitInterval) (s : Finset ι)
    {B : Set (ι → Bool)} (hB : MeasurableSet B) :
    (p : ℝ) ^ s.card * (bernoulliHomMeasure ι p).real (configOpenOn (s : Set ι) ⁻¹' B) ≤
      (bernoulliHomMeasure ι p).real B := by
  classical
  induction s using Finset.induction_on generalizing B with
  | empty =>
    rw [Finset.card_empty, pow_zero, one_mul, Finset.coe_empty, configOpenOn_empty,
      Set.preimage_id]
  | insert a s ha ih =>
    have hB' : MeasurableSet {η : ι → Bool | setCoord η a true ∈ B} :=
      measurable_setCoord a true hB
    have hpre : configOpenOn ((insert a s : Finset ι) : Set ι) ⁻¹' B =
        configOpenOn (s : Set ι) ⁻¹' {η | setCoord η a true ∈ B} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, configOpenOn_insert]
    have h1 := ih (B := {η : ι → Bool | setCoord η a true ∈ B}) hB'
    have h2 : (p : ℝ) * (bernoulliHomMeasure ι p).real {η | setCoord η a true ∈ B} ≤
        (bernoulliHomMeasure ι p).real B :=
      mul_measureReal_setCoord_true_le (fun _ : ι ↦ p) hB a
    have hp0 : (0 : ℝ) ≤ p := unitInterval.nonneg p
    rw [Finset.card_insert_of_notMem ha, hpre, pow_succ]
    calc (p : ℝ) ^ s.card * p * (bernoulliHomMeasure ι p).real
          (configOpenOn (s : Set ι) ⁻¹' {η | setCoord η a true ∈ B})
        = p * ((p : ℝ) ^ s.card * (bernoulliHomMeasure ι p).real
            (configOpenOn (s : Set ι) ⁻¹' {η | setCoord η a true ∈ B})) := by ring
      _ ≤ p * (bernoulliHomMeasure ι p).real {η | setCoord η a true ∈ B} :=
          mul_le_mul_of_nonneg_left h1 hp0
      _ ≤ (bernoulliHomMeasure ι p).real B := h2

/-- **Finite energy for a finite set of coordinates.** -/
theorem pow_mul_measureReal_configOpenOn_le_of_finite {ι : Type*} (p : unitInterval)
    {F : Set ι} (hF : F.Finite) {B : Set (ι → Bool)} (hB : MeasurableSet B) :
    (p : ℝ) ^ hF.toFinset.card * (bernoulliHomMeasure ι p).real (configOpenOn F ⁻¹' B) ≤
      (bernoulliHomMeasure ι p).real B := by
  have h := pow_card_mul_measureReal_configOpenOn_le p hF.toFinset hB
  rwa [Set.Finite.coe_toFinset] at h

/-! ### Boxes and their bonds -/

/-- The box `[-n, n]²` of the square lattice. -/
def squareBox (n : ℕ) : Set (ℤ × ℤ) := {v | v.1.natAbs ≤ n ∧ v.2.natAbs ≤ n}

theorem squareBox_finite (n : ℕ) : (squareBox n).Finite := by
  refine ((Set.finite_Icc (-(n : ℤ)) n).prod (Set.finite_Icc (-(n : ℤ)) n)).subset ?_
  rintro v ⟨h1, h2⟩
  exact Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨by omega, by omega⟩,
    Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩

/-- The bonds with both endpoints in the box `[-n, n]²`. -/
def squareBoxEdges (n : ℕ) : Set gridGraphZ2.edgeSet :=
  {e | ∀ x ∈ (e : Sym2 (ℤ × ℤ)), x ∈ squareBox n}

theorem squareBoxEdges_finite (n : ℕ) : (squareBoxEdges n).Finite := by
  have key : ∀ z : Sym2 (ℤ × ℤ), (∀ x ∈ z, x ∈ squareBox n) →
      z ∈ (fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ s(q.1, q.2)) '' (squareBox n ×ˢ squareBox n) := by
    refine Sym2.ind (motive := fun z ↦ (∀ x ∈ z, x ∈ squareBox n) →
      z ∈ (fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ s(q.1, q.2)) '' (squareBox n ×ˢ squareBox n)) ?_
    intro a b hab
    exact ⟨(a, b), Set.mk_mem_prod (hab a (Sym2.mem_mk_left a b))
      (hab b (Sym2.mem_mk_right a b)), rfl⟩
  have himg : (Subtype.val '' squareBoxEdges n).Finite := by
    refine (((squareBox_finite n).prod (squareBox_finite n)).image
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) ↦ s(q.1, q.2))).subset ?_
    rintro _ ⟨e, he, rfl⟩
    exact key e he
  exact Set.Finite.of_finite_image himg Subtype.val_injective.injOn

/-- After opening the box bonds, two adjacent box vertices are joined by an open bond. -/
theorem adj_configOpenOn_squareBoxEdges {n : ℕ} {ω : gridGraphZ2.edgeSet → Bool}
    {u v : ℤ × ℤ} (hu : u ∈ squareBox n) (hv : v ∈ squareBox n) (hadj : gridGraphZ2.Adj u v) :
    (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Adj u v := by
  refine ⟨hadj, configOpenOn_of_mem ?_⟩
  show ∀ x ∈ (s(u, v) : Sym2 (ℤ × ℤ)), x ∈ squareBox n
  intro x hx
  rcases Sym2.mem_iff.mp hx with rfl | rfl
  · exact hu
  · exact hv

/-- After opening the box bonds, every box vertex at `ℓ¹`-norm `m` is joined to the origin. -/
theorem reachable_origin_configOpenOn_squareBoxEdges (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool)
    (m : ℕ) : ∀ v ∈ squareBox n, v.1.natAbs + v.2.natAbs = m →
      (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Reachable (0, 0) v := by
  induction m with
  | zero =>
    intro v _ hv
    have h1 : v.1 = 0 := by omega
    have h2 : v.2 = 0 := by omega
    obtain rfl : v = (0, 0) := Prod.ext h1 h2
    exact Reachable.refl _
  | succ m ih =>
    intro v hv hvm
    have hv' : v.1.natAbs ≤ n ∧ v.2.natAbs ≤ n := hv
    obtain ⟨w, hw, hadj, hwm⟩ : ∃ w ∈ squareBox n, gridGraphZ2.Adj w v ∧
        w.1.natAbs + w.2.natAbs = m := by
      by_cases hx : v.1 = 0
      · by_cases hy : 0 < v.2
        · refine ⟨(v.1, v.2 - 1), ?_, ?_, ?_⟩ <;>
            simp only [squareBox, Set.mem_ofPred_eq, gridGraphZ2_adj] <;> omega
        · refine ⟨(v.1, v.2 + 1), ?_, ?_, ?_⟩ <;>
            simp only [squareBox, Set.mem_ofPred_eq, gridGraphZ2_adj] <;> omega
      · by_cases hpos : 0 < v.1
        · refine ⟨(v.1 - 1, v.2), ?_, ?_, ?_⟩ <;>
            simp only [squareBox, Set.mem_ofPred_eq, gridGraphZ2_adj] <;> omega
        · refine ⟨(v.1 + 1, v.2), ?_, ?_, ?_⟩ <;>
            simp only [squareBox, Set.mem_ofPred_eq, gridGraphZ2_adj] <;> omega
    exact (ih w hw hwm).trans (adj_configOpenOn_squareBoxEdges hw hv hadj).reachable

/-- **The opened box is connected.** -/
theorem reachable_configOpenOn_squareBoxEdges {n : ℕ} {ω : gridGraphZ2.edgeSet → Bool}
    {u w : ℤ × ℤ} (hu : u ∈ squareBox n) (hw : w ∈ squareBox n) :
    (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Reachable u w :=
  (reachable_origin_configOpenOn_squareBoxEdges n ω _ u hu rfl).symm.trans
    (reachable_origin_configOpenOn_squareBoxEdges n ω _ w hw rfl)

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
  obtain ⟨q⟩ := hw
  have key : ∀ (x y : ℤ × ℤ)
      (r : (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Walk x y),
      (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Reachable v x →
      (gridGraphZ2.bondOpenGraph ω).Reachable x y := by
    intro x y r
    induction r with
    | nil => intro _; exact Reachable.refl _
    | @cons a b c hab r ih =>
      intro hva
      have hvb := hva.trans hab.reachable
      obtain ⟨hG, hopen⟩ := hab
      have hnot : (⟨s(a, b), gridGraphZ2.mem_edgeSet.mpr hG⟩ : gridGraphZ2.edgeSet) ∉
          squareBoxEdges n := by
        intro hmem
        have hmem' : ∀ x ∈ (s(a, b) : Sym2 (ℤ × ℤ)), x ∈ squareBox n := hmem
        exact havoid a (hmem' a (Sym2.mem_mk_left a b)) hva
      rw [configOpenOn_of_notMem hnot] at hopen
      exact (show (gridGraphZ2.bondOpenGraph ω).Adj a b from ⟨hG, hopen⟩).reachable.trans
        (ih hvb)
  exact key v w q (Reachable.refl v)

/-! ### Events "at least `k` infinite clusters" -/

/-- The event that there are at least `k` distinct infinite open clusters: `k` vertices with
infinite open clusters, no two joined by an open path. -/
def squareAtLeastInf (k : ℕ) : Set (gridGraphZ2.edgeSet → Bool) :=
  {ω | ∃ v : Fin k → ℤ × ℤ, (∀ i, (gridGraphZ2.bondCluster ω (v i)).Infinite) ∧
    ∀ i j, i ≠ j → ¬ (gridGraphZ2.bondOpenGraph ω).Reachable (v i) (v j)}

theorem squareAtLeastInf_zero : squareAtLeastInf 0 = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- The events decrease in `k`. -/
theorem squareAtLeastInf_anti {j k : ℕ} (hjk : j ≤ k) :
    squareAtLeastInf k ⊆ squareAtLeastInf j := by
  rintro ω ⟨v, hinf, hsep⟩
  exact ⟨fun i ↦ v (Fin.castLE hjk i), fun i ↦ hinf _,
    fun i i' hii' ↦ hsep _ _ fun h ↦ hii' (Fin.castLE_injective hjk h)⟩

theorem measurableSet_squareAtLeastInf (k : ℕ) : MeasurableSet (squareAtLeastInf k) := by
  have heq : squareAtLeastInf k = ⋃ v : Fin k → ℤ × ℤ,
      (⋂ i, gridGraphZ2.bondInfClusterEvent (v i)) ∩
        ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), (gridGraphZ2.bondConnEvent (v i) (v j))ᶜ := by
    ext ω
    simp only [squareAtLeastInf, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, SimpleGraph.mem_bondInfClusterEvent,
      SimpleGraph.mem_bondConnEvent]
  rw [heq]
  exact MeasurableSet.iUnion fun v ↦
    (MeasurableSet.iInter fun i ↦ gridGraphZ2.measurableSet_bondInfClusterEvent (v i)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
        (gridGraphZ2.measurableSet_bondConnEvent (v i) (v j)).compl)

/-- An infinite cluster not joined to any of `j` distinct infinite clusters gives `j + 1`. -/
theorem mem_squareAtLeastInf_succ_of_not_reachable {j : ℕ} {ω : gridGraphZ2.edgeSet → Bool}
    {v : ℤ × ℤ} {w : Fin j → ℤ × ℤ} (hv : (gridGraphZ2.bondCluster ω v).Infinite)
    (hvw : ∀ i, ¬ (gridGraphZ2.bondOpenGraph ω).Reachable v (w i))
    (hwinf : ∀ i, (gridGraphZ2.bondCluster ω (w i)).Infinite)
    (hwsep : ∀ i i', i ≠ i' → ¬ (gridGraphZ2.bondOpenGraph ω).Reachable (w i) (w i')) :
    ω ∈ squareAtLeastInf (j + 1) := by
  refine ⟨Fin.cons v w, fun i ↦ ?_, fun i i' ↦ ?_⟩
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · rw [Fin.cons_zero]
      exact hv
    · rw [Fin.cons_succ]
      exact hwinf i
  · refine Fin.cases ?_ (fun i ↦ ?_) i
    · refine Fin.cases ?_ (fun i' ↦ ?_) i'
      · intro h
        exact absurd rfl h
      · intro _ h
        rw [Fin.cons_zero, Fin.cons_succ] at h
        exact hvw i' h
    · refine Fin.cases ?_ (fun i' ↦ ?_) i'
      · intro _ h
        rw [Fin.cons_zero, Fin.cons_succ] at h
        exact hvw i h.symm
      · intro h h'
        rw [Fin.cons_succ, Fin.cons_succ] at h'
        exact hwsep i i' (fun e ↦ h (congrArg Fin.succ e)) h'

/-! ### Translation invariance and the zero–one law -/

/-- The lattice vector `(n, 0)`. -/
def squareShiftVec (n : ℕ) : ℤ × ℤ := ((n : ℤ), 0)

/-- The configuration translated by `squareEdgeShift n`. -/
def squareShiftConfig (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool) : gridGraphZ2.edgeSet → Bool :=
  fun e ↦ ω (squareEdgeShift n e)

theorem squareEdgeShift_mk (n : ℕ) (a b : ℤ × ℤ) (h : s(a, b) ∈ gridGraphZ2.edgeSet)
    (h' : s(a + squareShiftVec n, b + squareShiftVec n) ∈ gridGraphZ2.edgeSet) :
    squareEdgeShift n ⟨s(a, b), h⟩ = ⟨s(a + squareShiftVec n, b + squareShiftVec n), h'⟩ :=
  Subtype.ext rfl

theorem gridGraphZ2_adj_add_iff (t u v : ℤ × ℤ) :
    gridGraphZ2.Adj (u + t) (v + t) ↔ gridGraphZ2.Adj u v := by
  simp only [gridGraphZ2_adj, Prod.fst_add, Prod.snd_add]
  omega

theorem bondOpenGraph_squareShiftConfig_adj (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool)
    (a b : ℤ × ℤ) :
    (gridGraphZ2.bondOpenGraph (squareShiftConfig n ω)).Adj a b ↔
      (gridGraphZ2.bondOpenGraph ω).Adj (a + squareShiftVec n) (b + squareShiftVec n) := by
  rw [SimpleGraph.bondOpenGraph_adj, SimpleGraph.bondOpenGraph_adj]
  constructor
  · rintro ⟨hab, hω⟩
    have hab' : gridGraphZ2.Adj (a + squareShiftVec n) (b + squareShiftVec n) :=
      (gridGraphZ2_adj_add_iff (squareShiftVec n) a b).mpr hab
    exact ⟨hab', (congrArg ω (squareEdgeShift_mk n a b (gridGraphZ2.mem_edgeSet.mpr hab)
      (gridGraphZ2.mem_edgeSet.mpr hab'))).symm.trans hω⟩
  · rintro ⟨hab', hω⟩
    have hab : gridGraphZ2.Adj a b := (gridGraphZ2_adj_add_iff (squareShiftVec n) a b).mp hab'
    exact ⟨hab, (congrArg ω (squareEdgeShift_mk n a b (gridGraphZ2.mem_edgeSet.mpr hab)
      (gridGraphZ2.mem_edgeSet.mpr hab'))).trans hω⟩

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
      (gridGraphZ2.bondOpenGraph ω).Reachable (u + squareShiftVec n) (v + squareShiftVec n) :=
  (Iso.reachable_iff (φ := squareShiftOpenIso n ω)).symm

theorem bondCluster_squareShiftConfig_infinite_iff (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool)
    (v : ℤ × ℤ) :
    (gridGraphZ2.bondCluster (squareShiftConfig n ω) v).Infinite ↔
      (gridGraphZ2.bondCluster ω (v + squareShiftVec n)).Infinite := by
  have hpre : gridGraphZ2.bondCluster (squareShiftConfig n ω) v =
      (fun w ↦ w + squareShiftVec n) ⁻¹' gridGraphZ2.bondCluster ω (v + squareShiftVec n) := by
    ext w
    exact reachable_squareShiftConfig_iff n ω v w
  have himg : (fun w ↦ w + squareShiftVec n) '' gridGraphZ2.bondCluster (squareShiftConfig n ω) v =
      gridGraphZ2.bondCluster ω (v + squareShiftVec n) := by
    rw [hpre]
    exact Set.image_preimage_eq _ fun w ↦ ⟨w - squareShiftVec n, sub_add_cancel w _⟩
  rw [← himg, Set.infinite_image_iff (add_left_injective (squareShiftVec n)).injOn]

/-- **Translation invariance.** Each event `squareAtLeastInf k` is invariant under the
horizontal lattice translations. -/
theorem squareShiftConfig_preimage_squareAtLeastInf (n k : ℕ) :
    squareShiftConfig n ⁻¹' squareAtLeastInf k = squareAtLeastInf k := by
  ext ω
  rw [Set.mem_preimage]
  constructor
  · rintro ⟨v, hinf, hsep⟩
    refine ⟨fun i ↦ v i + squareShiftVec n,
      fun i ↦ (bondCluster_squareShiftConfig_infinite_iff n ω (v i)).mp (hinf i),
      fun i j hij hr ↦ hsep i j hij ((reachable_squareShiftConfig_iff n ω (v i) (v j)).mpr hr)⟩
  · rintro ⟨v, hinf, hsep⟩
    refine ⟨fun i ↦ v i - squareShiftVec n, fun i ↦ ?_, fun i j hij hr ↦ ?_⟩
    · show (gridGraphZ2.bondCluster (squareShiftConfig n ω) (v i - squareShiftVec n)).Infinite
      rw [bondCluster_squareShiftConfig_infinite_iff, sub_add_cancel]
      exact hinf i
    · have hr' : (gridGraphZ2.bondOpenGraph (squareShiftConfig n ω)).Reachable
          (v i - squareShiftVec n) (v j - squareShiftVec n) := hr
      rw [reachable_squareShiftConfig_iff, sub_add_cancel, sub_add_cancel] at hr'
      exact hsep i j hij hr'

/-- **Zero–one law for the number of infinite clusters.** -/
theorem squareAtLeastInf_real_eq_zero_or_one (p : unitInterval) (k : ℕ) :
    (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 0 ∨
      (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1 :=
  square_bondMeasure_real_eq_zero_or_one_of_shift_invariant p
    (measurableSet_squareAtLeastInf k) fun n ↦ squareShiftConfig_preimage_squareAtLeastInf n k

/-- **The number of infinite clusters is almost surely constant.** There is `K : ℕ∞` such that
there are almost surely at least `k` infinite clusters for `k ≤ K` and almost surely fewer than
`k` for `k > K`. -/
theorem exists_squareAtLeastInf_real_eq (p : unitInterval) :
    ∃ K : ℕ∞, ∀ k : ℕ,
      ((k : ℕ∞) ≤ K → (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1) ∧
      (K < (k : ℕ∞) → (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 0) := by
  classical
  by_cases hall : ∀ k : ℕ, (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1
  · exact ⟨⊤, fun k ↦ ⟨fun _ ↦ hall k, fun h ↦ absurd h (not_lt.mpr le_top)⟩⟩
  · push_neg at hall
    obtain ⟨k₀, hk₀, hmin⟩ : ∃ k₀ : ℕ,
        (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k₀) ≠ 1 ∧
        ∀ k < k₀, (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1 :=
      ⟨Nat.find hall, Nat.find_spec hall, fun k hk ↦ not_ne_iff.mp (Nat.find_min hall hk)⟩
    have hzero : (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k₀) = 0 :=
      (squareAtLeastInf_real_eq_zero_or_one p k₀).resolve_right hk₀
    cases k₀ with
    | zero =>
      exact absurd (by rw [squareAtLeastInf_zero]; exact probReal_univ) hk₀
    | succ j =>
      refine ⟨(j : ℕ∞), fun k ↦ ⟨fun hk ↦ hmin k
        (Nat.lt_succ_of_le (ENat.natCast_le_natCast.mp hk)), fun hk ↦ ?_⟩⟩
      have hjk : j + 1 ≤ k := Nat.succ_le_of_lt (ENat.natCast_lt_natCast.mp hk)
      refine le_antisymm ?_ measureReal_nonneg
      calc (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k)
          ≤ (gridGraphZ2.bondMeasure p).real (squareAtLeastInf (j + 1)) :=
            measureReal_mono (squareAtLeastInf_anti hjk)
        _ = 0 := hzero

/-! ### Excluding finitely many clusters other than `0` and `1` -/

/-- The event that every infinite open cluster meets the box `[-n, n]²`. -/
def squareInfMeetBox (n : ℕ) : Set (gridGraphZ2.edgeSet → Bool) :=
  ⋂ v : ℤ × ℤ, ((gridGraphZ2.bondInfClusterEvent v)ᶜ ∪
    ⋃ u ∈ squareBox n, gridGraphZ2.bondConnEvent v u)

theorem mem_squareInfMeetBox (n : ℕ) (ω : gridGraphZ2.edgeSet → Bool) :
    ω ∈ squareInfMeetBox n ↔ ∀ v : ℤ × ℤ, (gridGraphZ2.bondCluster ω v).Infinite →
      ∃ u ∈ squareBox n, (gridGraphZ2.bondOpenGraph ω).Reachable v u := by
  rw [squareInfMeetBox, Set.mem_iInter]
  refine forall_congr' fun v ↦ ?_
  rw [imp_iff_not_or]
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_iUnion, exists_prop,
    SimpleGraph.mem_bondInfClusterEvent, SimpleGraph.mem_bondConnEvent]

theorem measurableSet_squareInfMeetBox (n : ℕ) : MeasurableSet (squareInfMeetBox n) :=
  MeasurableSet.iInter fun v ↦ (gridGraphZ2.measurableSet_bondInfClusterEvent v).compl.union
    (MeasurableSet.biUnion (Set.to_countable _) fun u _ ↦
      gridGraphZ2.measurableSet_bondConnEvent v u)

/-- **Finitely many infinite clusters all meet some box.** -/
theorem exists_mem_squareInfMeetBox_of_not_mem {k : ℕ} {ω : gridGraphZ2.edgeSet → Bool}
    (hω : ω ∉ squareAtLeastInf k) : ∃ n : ℕ, ω ∈ squareInfMeetBox n := by
  classical
  have hex : ∃ m, ω ∉ squareAtLeastInf m := ⟨k, hω⟩
  obtain ⟨m, hm, hmin⟩ : ∃ m, ω ∉ squareAtLeastInf m ∧ ∀ j < m, ω ∈ squareAtLeastInf j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ not_not.mp (Nat.find_min hex hj)⟩
  cases m with
  | zero =>
    exact absurd (show ω ∈ squareAtLeastInf 0 by
      rw [squareAtLeastInf_zero]; exact Set.mem_univ ω) hm
  | succ j =>
    obtain ⟨w, hwinf, hwsep⟩ := hmin j (Nat.lt_succ_self j)
    have hcov : ∀ v, (gridGraphZ2.bondCluster ω v).Infinite →
        ∃ i, (gridGraphZ2.bondOpenGraph ω).Reachable v (w i) := by
      intro v hv
      by_contra hnone
      push_neg at hnone
      exact hm (mem_squareAtLeastInf_succ_of_not_reachable hv hnone hwinf hwsep)
    refine ⟨Finset.univ.sup fun i ↦ max (w i).1.natAbs (w i).2.natAbs,
      (mem_squareInfMeetBox _ ω).mpr fun v hv ↦ ?_⟩
    obtain ⟨i, hi⟩ := hcov v hv
    have hle : max (w i).1.natAbs (w i).2.natAbs ≤
        Finset.univ.sup fun i ↦ max (w i).1.natAbs (w i).2.natAbs :=
      Finset.le_sup (f := fun i ↦ max (w i).1.natAbs (w i).2.natAbs) (Finset.mem_univ i)
    exact ⟨w i, ⟨(le_max_left _ _).trans hle, (le_max_right _ _).trans hle⟩, hi⟩

/-- **Merging in a box.** If every infinite open cluster of `ω` meets the box `[-n, n]²`, then
after opening every bond of the box there are no two distinct infinite open clusters. -/
theorem configOpenOn_squareBoxEdges_not_mem_squareAtLeastInf_two {n : ℕ}
    {ω : gridGraphZ2.edgeSet → Bool}
    (hmeet : ∀ v : ℤ × ℤ, (gridGraphZ2.bondCluster ω v).Infinite →
      ∃ u ∈ squareBox n, (gridGraphZ2.bondOpenGraph ω).Reachable v u) :
    configOpenOn (squareBoxEdges n) ω ∉ squareAtLeastInf 2 := by
  rintro ⟨v, hinf, hsep⟩
  have hle : gridGraphZ2.bondOpenGraph ω ≤
      gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω) :=
    gridGraphZ2.bondOpenGraph_mono (le_configOpenOn _ ω)
  have hhit : ∀ i, ∃ u ∈ squareBox n,
      (gridGraphZ2.bondOpenGraph (configOpenOn (squareBoxEdges n) ω)).Reachable (v i) u := by
    intro i
    by_contra hnone
    push_neg at hnone
    have hsub : gridGraphZ2.bondCluster (configOpenOn (squareBoxEdges n) ω) (v i) ⊆
        gridGraphZ2.bondCluster ω (v i) :=
      fun w hw ↦ reachable_of_reachable_configOpenOn_squareBoxEdges hnone hw
    obtain ⟨u, hu, hvu⟩ := hmeet (v i) (Set.Infinite.mono hsub (hinf i))
    exact hnone u hu (hvu.mono hle)
  obtain ⟨u₀, hu₀, h₀⟩ := hhit 0
  obtain ⟨u₁, hu₁, h₁⟩ := hhit 1
  exact hsep 0 1 (by decide)
    (h₀.trans ((reachable_configOpenOn_squareBoxEdges hu₀ hu₁).trans h₁.symm))

/-- **Two infinite clusters force infinitely many.** For `p > 0`, if there are almost surely at
least two infinite open clusters, then for every `k` there are almost surely at least `k`. -/
theorem squareAtLeastInf_real_eq_one_of_two (p : unitInterval) (hp : 0 < (p : ℝ))
    (h2 : (gridGraphZ2.bondMeasure p).real (squareAtLeastInf 2) = 1) (k : ℕ) :
    (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1 := by
  rcases squareAtLeastInf_real_eq_zero_or_one p k with hk | hk
  · exfalso
    have hcover : (squareAtLeastInf k)ᶜ ⊆ ⋃ n : ℕ, squareInfMeetBox n := fun ω hω ↦
      Set.mem_iUnion.mpr (exists_mem_squareInfMeetBox_of_not_mem (k := k) (ω := ω) hω)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (gridGraphZ2.bondMeasure p) (squareInfMeetBox n) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have hnull : (gridGraphZ2.bondMeasure p) (squareAtLeastInf k)ᶜ = 0 :=
        measure_mono_null hcover (measure_iUnion_null hcon)
      have hone : (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k)ᶜ = 1 := by
        rw [probReal_compl_eq_one_sub (measurableSet_squareAtLeastInf k), hk, sub_zero]
      rw [measureReal_def, hnull, ENNReal.toReal_zero] at hone
      exact zero_ne_one hone
    have hpos : 0 < (gridGraphZ2.bondMeasure p).real (squareInfMeetBox n) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos hn (measure_ne_top _ _)
    have hsub : squareInfMeetBox n ⊆
        configOpenOn (squareBoxEdges n) ⁻¹' (squareAtLeastInf 2)ᶜ := fun ω hω ↦
      configOpenOn_squareBoxEdges_not_mem_squareAtLeastInf_two ((mem_squareInfMeetBox n ω).mp hω)
    have hmono := measureReal_mono (μ := gridGraphZ2.bondMeasure p) hsub
    have hfe : (p : ℝ) ^ (squareBoxEdges_finite n).toFinset.card *
        (gridGraphZ2.bondMeasure p).real (configOpenOn (squareBoxEdges n) ⁻¹' (squareAtLeastInf 2)ᶜ)
        ≤ (gridGraphZ2.bondMeasure p).real (squareAtLeastInf 2)ᶜ :=
      pow_mul_measureReal_configOpenOn_le_of_finite p (squareBoxEdges_finite n)
        (measurableSet_squareAtLeastInf 2).compl
    have hzero2 : (gridGraphZ2.bondMeasure p).real (squareAtLeastInf 2)ᶜ = 0 := by
      rw [probReal_compl_eq_one_sub (measurableSet_squareAtLeastInf 2), h2, sub_self]
    have hpow : 0 < (p : ℝ) ^ (squareBoxEdges_finite n).toFinset.card := pow_pos hp _
    have hprod := mul_pos hpow (lt_of_lt_of_le hpos hmono)
    linarith
  · exact hk

/-- **The number of infinite clusters is `0`, `1` or `∞`.** For `p > 0`, either almost surely
there are no two distinct infinite open clusters, or almost surely there are infinitely many. -/
theorem squareAtLeastInf_two_real_eq_zero_or_forall_eq_one (p : unitInterval)
    (hp : 0 < (p : ℝ)) :
    (gridGraphZ2.bondMeasure p).real (squareAtLeastInf 2) = 0 ∨
      ∀ k : ℕ, (gridGraphZ2.bondMeasure p).real (squareAtLeastInf k) = 1 := by
  rcases squareAtLeastInf_real_eq_zero_or_one p 2 with h | h
  · exact Or.inl h
  · exact Or.inr (squareAtLeastInf_real_eq_one_of_two p hp h)

end Coelestis.CriticalPhenomena
