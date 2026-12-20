import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Selling reduction of rank-three lattices (SS-31)

**Theory.** Selling (1874) reduction: every lattice in three-dimensional Euclidean space has an
*obtuse superbase*, and Selling's elementary move reaches one from any superbase, in particular
from the superbase of any lattice basis.

**Setting.** The ambient space is `EuclideanSpace ℝ (Fin 3)`. The lattice is
`L = Submodule.span ℤ (Set.range b)` for an `ℝ`-basis `b : Module.Basis (Fin 3) ℝ _`; this is
exactly a full-rank discrete subgroup of `ℝ³`.

**Superbases.** A superbase of `L` is a family `v : Fin 4 → ℝ³` with `v 0 + v 1 + v 2 + v 3 = 0`
whose `ℤ`-span is `L` (`IsSuperbase`). Because the four vectors sum to zero, each one is minus the
sum of the other three, so the `ℤ`-span of any three of them is again `L`
(`IsSuperbase.span_succAbove`); since `L` spans `ℝ³`, any three are `ℝ`-linearly independent
(`IsSuperbase.linearIndependent_succAbove`). Hence any three of them form a `ℤ`-basis of `L`,
which is the textbook definition. We state the definition through the span of all four vectors
because it is symmetric in the indices and the two properties above recover the textbook form.
A superbase is *obtuse* when `⟪v i, v j⟫ ≤ 0` for all `i ≠ j` (`IsObtuseSuperbase`).

**Selling move.** For `i ≠ j`, `sellingMove v i j` replaces `v i` by `-v i`, keeps `v j`, and
replaces each of the two remaining vectors `v k` by `v k + v i`. It is again a superbase of the
same lattice (`IsSuperbase.sellingMove`), and when the vectors sum to zero
`Σ ‖·‖²` drops by exactly `2⟪v i, v j⟫` (`superbaseNormSum_sellingMove`). A Selling step
(`SellingStep`) is this move applied to a pair with `⟪v i, v j⟫ > 0`.

**Results.**
* `selling_reduction_superbase`: from every superbase of `L`, a finite chain of Selling steps
  reaches an obtuse superbase of `L`.
* `selling_reduction`: the same, starting from the superbase `(-(b₀+b₁+b₂), b₀, b₁, b₂)` of the
  lattice basis `b` (`superbaseOfBasis`).
* `exists_obtuse_superbase`: every such lattice has an obtuse superbase.

**Proof sketch.** The move identities are finite computations over `Fin 4`. For termination, any
superbase with `Σ ‖v i‖² ≤ C` has every vector in `L ∩ closedBall 0 (1 + |C|)`, which is finite
because `L` is discrete (`ZSpan.setFinite_inter`); so only finitely many superbases lie below a
given norm sum. Strong induction on the number of superbases with strictly smaller norm sum
finishes the argument, since a Selling step strictly lowers the norm sum.

**Assumptions.** Only that `b` is an `ℝ`-basis of `ℝ³`; no integrality of the Gram matrix is used.

**Not covered.** The classification of reduced superbases into the 24 Delaunay (Voronoi) sorts and
their assignment to Bravais classes; uniqueness of the obtuse superbase (up to the known
ambiguities); lattices in dimensions other than three; bounds on the number of steps.

Catalogue id: SS-31 (scoped result for SS-11).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- A superbase of the lattice `L ⊆ ℝ³`: four vectors summing to zero whose `ℤ`-span is `L`. -/
def IsSuperbase (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)))
    (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∑ i, v i = 0 ∧ span ℤ (Set.range v) = L

/-- A superbase is obtuse when all pairwise inner products of distinct vectors are `≤ 0`. -/
def IsObtuseSuperbase (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ 0

/-- The Selling norm sum `Σᵢ ‖vᵢ‖²`. -/
noncomputable def superbaseNormSum (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ‖v i‖ ^ 2

/-- Selling's move at the pair `(i, j)`: `vᵢ ↦ -vᵢ`, `vⱼ ↦ vⱼ`, `vₖ ↦ vₖ + vᵢ` otherwise. -/
def sellingMove (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (i j : Fin 4) :
    Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  fun k => if k = i then -v i else if k = j then v j else v k + v i

/-- One Selling step: the move at a pair of distinct vectors with positive inner product. -/
def SellingStep (v w : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ i j, i ≠ j ∧ 0 < ⟪v i, v j⟫ ∧ w = sellingMove v i j

/-- The superbase `(-(b₀+b₁+b₂), b₀, b₁, b₂)` attached to a basis `b`. -/
noncomputable def superbaseOfBasis (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![-(b 0 + b 1 + b 2), b 0, b 1, b 2]

section Move

variable (v : Fin 4 → EuclideanSpace ℝ (Fin 3))

theorem sellingMove_left (i j : Fin 4) : sellingMove v i j i = -v i := by
  simp [sellingMove]

theorem sellingMove_right {i j : Fin 4} (hij : i ≠ j) : sellingMove v i j j = v j := by
  simp [sellingMove, Ne.symm hij]

theorem sellingMove_other {i j k : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) :
    sellingMove v i j k = v k + v i := by
  simp [sellingMove, hki, hkj]

/-- The Selling move preserves the vector sum. -/
theorem sum_sellingMove {i j : Fin 4} (hij : i ≠ j) :
    ∑ k, sellingMove v i j k = ∑ k, v k := by
  fin_cases i <;> fin_cases j <;> simp_all [sellingMove, Fin.sum_univ_four] <;> abel

/-- The Selling move preserves the `ℤ`-span. -/
theorem span_sellingMove {i j : Fin 4} (hij : i ≠ j) :
    span ℤ (Set.range (sellingMove v i j)) = span ℤ (Set.range v) := by
  apply le_antisymm
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    unfold sellingMove
    split_ifs
    · exact neg_mem (subset_span ⟨_, rfl⟩)
    · exact subset_span ⟨_, rfl⟩
    · exact add_mem (subset_span ⟨_, rfl⟩) (subset_span ⟨_, rfl⟩)
  · rw [span_le]
    rintro _ ⟨k, rfl⟩
    have hMem : ∀ m, sellingMove v i j m ∈ span ℤ (Set.range (sellingMove v i j)) :=
      fun m => subset_span ⟨m, rfl⟩
    by_cases hki : k = i
    · subst hki
      have h := neg_mem (hMem k)
      rwa [sellingMove_left, neg_neg] at h
    by_cases hkj : k = j
    · subst hkj
      have h := hMem k
      rwa [sellingMove_right v hij] at h
    have h := add_mem (hMem k) (hMem i)
    rwa [sellingMove_other v hki hkj, sellingMove_left, add_neg_cancel_right] at h

/-- Exact norm-sum identity: for vectors summing to zero, the Selling move at `(i, j)` lowers
`Σ ‖vₖ‖²` by exactly `2⟪vᵢ, vⱼ⟫`. -/
theorem superbaseNormSum_sellingMove (hSum : ∑ k, v k = 0) {i j : Fin 4} (hij : i ≠ j) :
    superbaseNormSum (sellingMove v i j) = superbaseNormSum v - 2 * ⟪v i, v j⟫ := by
  have hKey : ∑ k, ⟪v k, v i⟫ = 0 := by rw [← sum_inner, hSum, inner_zero_left]
  simp only [superbaseNormSum, Fin.sum_univ_four] at hKey ⊢
  have c01 := real_inner_comm (v 0) (v 1)
  have c02 := real_inner_comm (v 0) (v 2)
  have c03 := real_inner_comm (v 0) (v 3)
  have c12 := real_inner_comm (v 1) (v 2)
  have c13 := real_inner_comm (v 1) (v 3)
  have c23 := real_inner_comm (v 2) (v 3)
  fin_cases i <;> fin_cases j <;>
    simp_all [sellingMove, norm_add_sq_real] <;> linarith

end Move

/-- A Selling move turns a superbase of `L` into a superbase of `L`. -/
theorem IsSuperbase.sellingMove {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) {i j : Fin 4} (hij : i ≠ j) :
    IsSuperbase L (sellingMove v i j) :=
  ⟨by rw [sum_sellingMove v hij, hv.1], by rw [span_sellingMove v hij, hv.2]⟩

/-- Any three vectors of a superbase already span the lattice over `ℤ`. -/
theorem IsSuperbase.span_succAbove {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) (k : Fin 4) :
    span ℤ (Set.range fun m : Fin 3 => v (k.succAbove m)) = L := by
  rw [← hv.2]
  apply le_antisymm
  · exact span_mono (by rintro _ ⟨m, rfl⟩; exact ⟨_, rfl⟩)
  · rw [span_le]
    rintro _ ⟨m, rfl⟩
    by_cases hm : m = k
    · subst hm
      have hk : v m = -∑ i, v (m.succAbove i) := by
        have h := hv.1
        rw [Fin.sum_univ_succAbove _ m] at h
        exact eq_neg_of_add_eq_zero_left h
      rw [hk]
      exact neg_mem (sum_mem fun i _ => subset_span ⟨i, rfl⟩)
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hm
      exact subset_span ⟨i, rfl⟩

/-- Any three vectors of a superbase of a full lattice are `ℝ`-linearly independent; together
with `IsSuperbase.span_succAbove` they form a `ℤ`-basis of the lattice. -/
theorem IsSuperbase.linearIndependent_succAbove
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (k : Fin 4) :
    LinearIndependent ℝ fun m : Fin 3 => v (k.succAbove m) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · rw [← b.span_eq, span_le]
    rintro _ ⟨m, rfl⟩
    have hm : b m ∈ span ℤ (Set.range fun m : Fin 3 => v (k.succAbove m)) := by
      rw [hv.span_succAbove k]
      exact subset_span ⟨m, rfl⟩
    exact span_le_restrictScalars ℤ ℝ _ hm
  · simp

/-- The superbase attached to a lattice basis is a superbase of the lattice. -/
theorem superbaseOfBasis_isSuperbase (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsSuperbase (span ℤ (Set.range b)) (superbaseOfBasis b) := by
  refine ⟨?_, ?_⟩
  · simp only [superbaseOfBasis, Fin.sum_univ_four]
    simp
    abel
  · apply le_antisymm
    · rw [span_le]
      rintro _ ⟨k, rfl⟩
      have h : ∀ m, b m ∈ span ℤ (Set.range b) := fun m => subset_span ⟨m, rfl⟩
      fin_cases k
      · exact neg_mem (add_mem (add_mem (h 0) (h 1)) (h 2))
      · exact h 0
      · exact h 1
      · exact h 2
    · rw [span_le]
      rintro _ ⟨m, rfl⟩
      exact subset_span ⟨m.succ, by fin_cases m <;> rfl⟩

/-- Discreteness: only finitely many superbases of a lattice have norm sum at most `C`. -/
theorem finite_superbases_normSum_le (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (C : ℝ) :
    {w | IsSuperbase (span ℤ (Set.range b)) w ∧ superbaseNormSum w ≤ C}.Finite := by
  have hF := ZSpan.setFinite_inter b
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 3))) (r := 1 + |C|))
  refine (Set.Finite.pi (t := fun _ : Fin 4 =>
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 + |C|) ∩ span ℤ (Set.range b))
    fun _ => hF).subset ?_
  rintro w ⟨⟨_, hSpan⟩, hLe⟩
  rw [Set.mem_univ_pi]
  intro k
  refine ⟨?_, ?_⟩
  · rw [mem_closedBall_zero_iff]
    have hk : ‖w k‖ ^ 2 ≤ superbaseNormSum w :=
      Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ k)
    nlinarith [sq_nonneg (‖w k‖ - 1), le_abs_self C, norm_nonneg (w k)]
  · rw [SetLike.mem_coe, ← hSpan]
    exact subset_span ⟨k, rfl⟩

/-- **Selling reduction (superbase form).** From every superbase of a lattice in `ℝ³`, finitely
many Selling steps reach an obtuse superbase of the same lattice. -/
theorem selling_reduction_superbase (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (hv : IsSuperbase (span ℤ (Set.range b)) v) :
    ∃ w, Relation.ReflTransGen SellingStep v w ∧
      IsSuperbase (span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w := by
  set L := span ℤ (Set.range b) with hL
  suffices H : ∀ n : ℕ, ∀ v, IsSuperbase L v →
      {w | IsSuperbase L w ∧ superbaseNormSum w < superbaseNormSum v}.ncard = n →
      ∃ w, Relation.ReflTransGen SellingStep v w ∧ IsSuperbase L w ∧ IsObtuseSuperbase w from
    H _ v hv rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv hn
    by_cases hObt : IsObtuseSuperbase v
    · exact ⟨v, Relation.ReflTransGen.refl, hv, hObt⟩
    simp only [IsObtuseSuperbase, not_forall, not_le] at hObt
    obtain ⟨i, j, hij, hPos⟩ := hObt
    have hv' : IsSuperbase L (sellingMove v i j) := hv.sellingMove hij
    have hLt : superbaseNormSum (sellingMove v i j) < superbaseNormSum v := by
      rw [superbaseNormSum_sellingMove v hv.1 hij]
      linarith
    have hSub : {w | IsSuperbase L w ∧
        superbaseNormSum w < superbaseNormSum (sellingMove v i j)} ⊂
        {w | IsSuperbase L w ∧ superbaseNormSum w < superbaseNormSum v} := by
      have hLe : {w | IsSuperbase L w ∧
          superbaseNormSum w < superbaseNormSum (sellingMove v i j)} ⊆
          {w | IsSuperbase L w ∧ superbaseNormSum w < superbaseNormSum v} :=
        fun w hw => ⟨hw.1, hw.2.trans hLt⟩
      rw [Set.ssubset_iff_of_subset hLe]
      exact ⟨sellingMove v i j, ⟨hv', hLt⟩, fun h => lt_irrefl _ h.2⟩
    have hFin : {w | IsSuperbase L w ∧ superbaseNormSum w < superbaseNormSum v}.Finite :=
      (finite_superbases_normSum_le b (superbaseNormSum v)).subset fun w hw => ⟨hw.1, hw.2.le⟩
    have hCard := Set.ncard_lt_ncard hSub hFin
    rw [hn] at hCard
    obtain ⟨w, hReach, hw, hwObt⟩ := ih _ hCard (sellingMove v i j) hv' rfl
    exact ⟨w, Relation.ReflTransGen.head ⟨i, j, hij, hPos, rfl⟩ hReach, hw, hwObt⟩

/-- **Selling reduction.** Starting from the superbase `(-(b₀+b₁+b₂), b₀, b₁, b₂)` of any lattice
basis `b` of `ℝ³`, finitely many Selling steps reach an obtuse superbase of the same lattice. -/
theorem selling_reduction (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ w, Relation.ReflTransGen SellingStep (superbaseOfBasis b) w ∧
      IsSuperbase (span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w :=
  selling_reduction_superbase b _ (superbaseOfBasis_isSuperbase b)

/-- Every lattice in `ℝ³` has an obtuse superbase. -/
theorem exists_obtuse_superbase (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ w, IsSuperbase (span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w := by
  obtain ⟨w, -, hw, hObt⟩ := selling_reduction b
  exact ⟨w, hw, hObt⟩

end Coelestis.SolidState
