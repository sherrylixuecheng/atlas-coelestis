import Coelestis.Kinetics.DirectedMatrixTree
import CRNT.Equilibria.TreeConstants

/-!
# KN-14 · The linkage-class kinetic cofactor

In a finite mass-action network, the kinetic map uses column vectors and counts inflow
minus outflow. Restrict its negative transpose to the linkage class of a root, delete
the root row and column, and index the resulting square matrix by the other class vertices.
The determinant is the CRNT tree constant, with separate contributions from parallel
reaction channels.

The proof expands each row over the outgoing reactions from that vertex. The determinant
of a fixed choice of reactions is its root-reachability indicator, and the reachable
choices correspond to the rooted CRNT in-arborescences. No weak reversibility is needed.

Catalogue id: KN-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open Matrix Finset
open scoped Classical

variable {S : Type} [DecidableEq S] [Fintype S]

/-- A root's undirected linkage class, including the root itself. -/
abbrev KineticTreeClass (N : CRNT.Network S) (root : N.ComplexIdx) :=
  {c : N.ComplexIdx // N.SameLinkage root c}

/-- The distinguished member of its own linkage class. -/
def kineticTreeRoot (N : CRNT.Network S) (root : N.ComplexIdx) : KineticTreeClass N root :=
  ⟨root, CRNT.Network.Linked.refl N root.1⟩

/-- Indices of the linkage block after removing the chosen root. -/
abbrev KineticTreeNonroot (N : CRNT.Network S) (root : N.ComplexIdx) :=
  {c : KineticTreeClass N root // c ≠ kineticTreeRoot N root}

/-- Principal minor of the negative transpose of the kinetic Laplacian in the root's class. -/
noncomputable def kineticTreeMinor (N : CRNT.Network S) (κ : N.RateConstants)
    (root : N.ComplexIdx) : Matrix (KineticTreeNonroot N root) (KineticTreeNonroot N root) ℝ :=
  fun i j => -N.kineticMap κ (Pi.single i.1.1 1) j.1.1

section

variable (N : CRNT.Network S) (root : N.ComplexIdx)

local notation "V" => KineticTreeNonroot N root
local notation "Outgoing" i => {r : N.R // N.sourceIdx r = (i : V).1.1}

private def rootOption : Option V ≃ KineticTreeClass N root :=
  Equiv.optionSubtypeNe (kineticTreeRoot N root)

private def treeVertex (o : Option V) : N.ComplexIdx :=
  (rootOption N root o).1

private theorem treeVertex_injective : Function.Injective (treeVertex N root) :=
  Subtype.val_injective.comp (rootOption N root).injective

private theorem target_linkage (i : V) (r : Outgoing i) :
    N.SameLinkage root (N.targetIdx r.1) := by
  have h : N.Linked (N.sourceIdx r.1).1 (N.targetIdx r.1).1 := N.linked_of_reaction r.1
  rw [r.2] at h
  apply CRNT.Network.Linked.trans i.1.2
  exact h

private noncomputable def targetOption (i : V) (r : Outgoing i) : Option V :=
  (rootOption N root).symm ⟨N.targetIdx r.1, target_linkage N root i r⟩

private theorem treeVertex_targetOption (i : V) (r : Outgoing i) :
    treeVertex N root (targetOption N root i r) = N.targetIdx r.1 := by
  simp [treeVertex, targetOption]

private noncomputable def picked (g : ∀ i : V, Outgoing i) : Finset N.R :=
  Finset.univ.image (fun i => (g i).1)

private theorem picked_injective (g : ∀ i : V, Outgoing i) :
    Function.Injective (fun i => (g i).1) := by
  intro i j h
  have hSource : i.1.1 = j.1.1 := (g i).2.symm.trans ((congrArg N.sourceIdx h).trans (g j).2)
  exact Subtype.ext (Subtype.ext hSource)

private theorem picked_edge (g : ∀ i : V, Outgoing i) (i : V) :
    N.SelectedEdge (picked N root g) (treeVertex N root (some i))
      (treeVertex N root (targetOption N root i (g i))) :=
  ⟨(g i).1, Finset.mem_image_of_mem _ (Finset.mem_univ i), (g i).2,
    (treeVertex_targetOption N root i (g i)).symm⟩

private theorem picked_reaches (g : ∀ i : V, Outgoing i) (a : Option V) :
    N.SelectedReaches (picked N root g) (treeVertex N root a) root ↔
      ∃ n : ℕ, (rootedStep (fun i => targetOption N root i (g i)))^[n] a = none := by
  let f := fun i => targetOption N root i (g i)
  constructor
  · intro h
    have hPath {b : N.ComplexIdx}
        (hb : N.SelectedReaches (picked N root g) (treeVertex N root a) b) :
        ∃ n : ℕ, treeVertex N root ((rootedStep f)^[n] a) = b := by
      induction hb with
      | refl => exact ⟨0, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨n, hn⟩ := ih
        obtain ⟨r, hr, hsrc, htgt⟩ := hbc
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
        have hAt : (rootedStep f)^[n] a = some i :=
          treeVertex_injective N root (hn.trans (hsrc.symm.trans (g i).2))
        refine ⟨n + 1, ?_⟩
        rw [Function.iterate_succ_apply', hAt]
        exact (treeVertex_targetOption N root i (g i)).trans htgt
    obtain ⟨n, hn⟩ := hPath h
    exact ⟨n, treeVertex_injective N root hn⟩
  · rintro ⟨n, hn⟩
    revert a
    induction n with
    | zero =>
      intro a ha
      have : a = none := ha
      subst a
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      intro a ha
      cases a with
      | none => exact Relation.ReflTransGen.refl
      | some i =>
        rw [Function.iterate_succ_apply] at ha
        exact Relation.ReflTransGen.head (picked_edge N root g i) (ih _ ha)

private theorem picked_rooted_iff (g : ∀ i : V, Outgoing i) :
    N.IsRootedInArborescence root (picked N root g) ↔
      ReachesRoot (fun i => targetOption N root i (g i)) := by
  constructor
  · intro h i
    exact (picked_reaches N root g (some i)).1 (h.2.2.2 i.1.1 i.1.2)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc hne
      let i : V := ⟨⟨c, hc⟩, fun h => hne (congrArg Subtype.val h)⟩
      refine ⟨(g i).1, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), (g i).2⟩, ?_⟩
      rintro r ⟨hr, hsrc⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      have hji : j = i := Subtype.ext (Subtype.ext ((g j).2.symm.trans hsrc))
      rw [hji]
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      exact fun h => i.2 (Subtype.ext ((g i).2.symm.trans h))
    · intro r hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      rw [(g i).2]
      exact i.1.2
    · intro c hc
      let vertex : KineticTreeClass N root := ⟨c, hc⟩
      let o := (rootOption N root).symm vertex
      have ho : treeVertex N root o = c := by simp [o, treeVertex, vertex]
      rw [← ho]
      apply (picked_reaches N root g o).2
      cases o with
      | none => exact ⟨0, rfl⟩
      | some i => exact h i

private theorem picked_surjective {T : Finset N.R}
    (hT : N.IsRootedInArborescence root T) :
    ∃ g : ∀ i : V, Outgoing i, picked N root g = T := by
  let choose (i : V) := (hT.1 i.1.1 i.1.2 (fun h => i.2 (Subtype.ext h))).exists
  let g (i : V) : Outgoing i :=
    ⟨Classical.choose (choose i), (Classical.choose_spec (choose i)).2⟩
  have hg (i : V) : (g i).1 ∈ T := (Classical.choose_spec (choose i)).1
  refine ⟨g, Finset.Subset.antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact hg i
  · intro r hr
    let i : V := ⟨⟨N.sourceIdx r, hT.2.2.1 r hr⟩,
      fun h => hT.2.1 r hr (congrArg Subtype.val h)⟩
    obtain ⟨t, _, hu⟩ := hT.1 i.1.1 i.1.2 (fun h => i.2 (Subtype.ext h))
    have hEq : (g i).1 = r := (hu (g i).1 ⟨hg i, (g i).2⟩).trans (hu r ⟨hr, rfl⟩).symm
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hEq⟩

private theorem picked_set_injective : Function.Injective (picked N root) := by
  intro g h hEq
  funext i
  apply Subtype.ext
  have hi : (g i).1 ∈ picked N root h := hEq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
  have hji : j = i := Subtype.ext (Subtype.ext
    ((h j).2.symm.trans ((congrArg N.sourceIdx hj).trans (g i).2)))
  exact hji ▸ hj.symm

private theorem picked_weight (κ : N.RateConstants) (g : ∀ i : V, Outgoing i) :
    N.treeWeight κ (picked N root g) = ∏ i, κ.k (g i).1 := by
  unfold CRNT.Network.treeWeight picked
  exact Finset.prod_image (picked_injective N root g).injOn

private theorem indicator_det (f : V → Option V) :
    Matrix.det (fun i j : V => (if i = j then (1 : ℝ) else 0) -
      (if f i = some j then 1 else 0)) = if ReachesRoot f then 1 else 0 := by
  let w : V → Option V → ℝ := fun i t => if f i = t then 1 else 0
  have hM : reducedLaplacian w = fun i j => (if i = j then (1 : ℝ) else 0) -
      (if f i = some j then 1 else 0) := by
    ext i j
    simp [reducedLaplacian, w, eq_comm]
  rw [← hM, directed_matrix_tree]
  rw [Finset.sum_eq_single f]
  · simp [w]
  · intro g _ hgf
    have hd : ∃ i, f i ≠ g i := by
      by_contra! h
      exact hgf (funext h).symm
    obtain ⟨i, hi⟩ := hd
    have hp : ∏ j, w j (g j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    simp [hp]
  · simp

private theorem kineticMinor_rows (κ : N.RateConstants) (i j : V) :
    kineticTreeMinor N κ root i j =
      ∑ r : Outgoing i, κ.k r.1 * ((if i = j then 1 else 0) -
        (if targetOption N root i r = some j then 1 else 0)) := by
  have heq : i.1.1 = j.1.1 ↔ i = j :=
    ⟨fun h => Subtype.ext (Subtype.ext h), congrArg (fun v : V => v.1.1)⟩
  have ht (r : Outgoing i) : targetOption N root i r = some j ↔ N.targetIdx r.1 = j.1.1 := by
    rw [← treeVertex_targetOption N root i r]
    exact (treeVertex_injective N root).eq_iff.symm
  rw [kineticTreeMinor, N.kineticMap_apply, ← Finset.sum_neg_distrib]
  simp only [Pi.single_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun r : N.R => N.sourceIdx r = i.1.1)]
  have hz : ∑ r ∈ Finset.univ.filter (fun r : N.R => ¬ N.sourceIdx r = i.1.1),
      -(κ.k r * (if N.sourceIdx r = i.1.1 then 1 else 0) *
        ((if N.targetIdx r = j.1.1 then 1 else 0) -
          (if N.sourceIdx r = j.1.1 then 1 else 0))) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    simp [(Finset.mem_filter.mp hr).2]
  rw [hz, add_zero, Finset.sum_subtype _ (fun r => Finset.mem_filter_univ r)]
  apply Finset.sum_congr rfl
  intro r _
  simp only [ht r, r.2, heq, ite_true, mul_one]
  ring

end

/-- The principal linkage-class kinetic cofactor equals the rooted reaction-tree constant. -/
theorem kinetic_tree_cofactor (N : CRNT.Network S) (κ : N.RateConstants)
    (root : N.ComplexIdx) :
    (kineticTreeMinor N κ root).det = N.treeConstant κ root := by
  let V := KineticTreeNonroot N root
  let Outgoing (i : V) := {r : N.R // N.sourceIdx r = i.1.1}
  let row (i : V) (r : Outgoing i) (j : V) : ℝ :=
    (if i = j then 1 else 0) - (if targetOption N root i r = some j then 1 else 0)
  have hRows : kineticTreeMinor N κ root = fun i => ∑ r : Outgoing i, κ.k r.1 • row i r := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, row]
    exact kineticMinor_rows N root κ i j
  have hExpand : (kineticTreeMinor N κ root).det =
      ∑ g : ∀ i : V, Outgoing i, (∏ i, κ.k (g i).1) * Matrix.det (fun i => row i (g i)) := by
    have hMulti := (Matrix.detRowAlternating (n := V) (R := ℝ)).toMultilinearMap.map_sum
      (fun i (r : Outgoing i) => κ.k r.1 • row i r)
    have hLeft : (kineticTreeMinor N κ root).det =
        (Matrix.detRowAlternating (n := V) (R := ℝ)).toMultilinearMap
          (fun i => ∑ r : Outgoing i, κ.k r.1 • row i r) := by
      rw [hRows]
      rfl
    rw [hLeft, hMulti]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  rw [hExpand]
  simp_rw [show ∀ g : ∀ i : V, Outgoing i, Matrix.det (fun i => row i (g i)) =
      if ReachesRoot (fun i => targetOption N root i (g i)) then 1 else 0 from
    fun g => indicator_det N root _]
  simp_rw [← picked_rooted_iff N root]
  rw [show (∑ g : ∀ i : V, Outgoing i,
      (∏ i, κ.k (g i).1) * (if N.IsRootedInArborescence root (picked N root g) then 1 else 0)) =
      ∑ g ∈ Finset.univ.filter (fun g => N.IsRootedInArborescence root (picked N root g)),
        ∏ i, κ.k (g i).1 from by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs
    · rw [mul_one]
    · rw [mul_zero]]
  unfold CRNT.Network.treeConstant
  refine Finset.sum_bij (fun g _ => picked N root g) ?_ ?_ ?_ ?_
  · intro g hg
    exact (N.mem_rootedInArborescences_iff root _).2 (Finset.mem_filter.mp hg).2
  · intro g _ h _ heq
    exact picked_set_injective N root heq
  · intro T hT
    have hRoot := (N.mem_rootedInArborescences_iff root T).1 hT
    obtain ⟨g, hg⟩ := picked_surjective N root hRoot
    exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg.symm ▸ hRoot⟩, hg⟩
  · intro g _
    exact (picked_weight N root κ g).symm

end Coelestis.Kinetics
