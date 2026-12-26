import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# KN-14 (extension draft) · Directed matrix-tree theorem as a determinant

**Theory and setting.** A finite set `V` of non-root vertices together with one root, modelled by
`Option V` with `none` the root. `k i t` is the weight (rate constant) of the edge `i → t`, over any
commutative ring. The reduced Laplacian has diagonal entries `Σ_t k i t` and off-diagonal entries
`−k i j`; the row and column of the root are deleted. Self-loop weights cancel.

**Result.** The determinant of the reduced Laplacian is the sum, over all choices `f` of one
outgoing edge per non-root vertex whose iteration carries every vertex to the root, of the
products `∏ i, k i (f i)`. These choices are exactly the spanning trees oriented toward the root.

**Proof sketch.** Each row is a combination `Σ_t k i t • (e_i − e_t)`, with `e_root = 0`. By
multilinearity the determinant is a sum over all `f` of `∏ k i (f i)` times the determinant of
`1 − P_f`. If `f` carries everything to the root, order the vertices by the number of steps:
`1 − P_f` is block triangular with identity diagonal blocks, so its determinant is `1`.
Otherwise the indicator of the vertices that never reach the root is a nonzero kernel vector,
so the determinant is `0`.

**Not covered.** The identification with the vendored `CRNT.Network` tree constants, which are
indexed by spanning trees of linkage classes.

Catalogue id: KN-14. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step of an edge choice, with the root absorbing. -/
def rootedStep {V : Type*} (f : V → Option V) (o : Option V) : Option V := o.bind f

/-- Every vertex is carried to the root after finitely many steps. -/
def ReachesRoot {V : Type*} (f : V → Option V) : Prop :=
  ∀ i, ∃ m : ℕ, (rootedStep f)^[m] (some i) = none

/-- Laplacian with the root row and column deleted. -/
def reducedLaplacian {R : Type*} [CommRing R] (k : V → Option V → R) : Matrix V V R :=
  fun i j => (if i = j then ∑ t, k i t else 0) - k i (some j)

private def choiceMatrix (R : Type*) [CommRing R] (f : V → Option V) : Matrix V V R :=
  fun i j => (if i = j then 1 else 0) - (if f i = some j then 1 else 0)

private lemma step_none {V : Type*} (f : V → Option V) (m : ℕ) :
    (rootedStep f)^[m] none = none := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; exact ih

private lemma det_choice_of_reaches (R : Type*) [CommRing R] (f : V → Option V)
    (h : ReachesRoot f) : (choiceMatrix R f).det = 1 := by
  classical
  let r : V → ℕ := fun i => Nat.find (h i)
  have hEdge : ∀ i j, f i = some j → r j < r i := by
    intro i j hij
    have hi : (rootedStep f)^[r i] (some i) = none := Nat.find_spec (h i)
    cases hr : r i with
    | zero =>
      rw [hr] at hi
      simp at hi
    | succ m =>
      rw [hr, Function.iterate_succ_apply] at hi
      have hStep : rootedStep f (some i) = some j := hij
      rw [hStep] at hi
      have hle : r j ≤ m := Nat.find_min' (h j) hi
      omega
  have hTri : ((choiceMatrix R f)ᵀ).BlockTriangular r := by
    intro i j hij
    have hne : ¬ j = i := fun e => by rw [e] at hij; exact lt_irrefl _ hij
    have hNo : ¬ f j = some i := fun e => absurd (hEdge j i e) (not_lt.mpr hij.le)
    simp [choiceMatrix, Matrix.transpose_apply, hne, hNo]
  rw [← Matrix.det_transpose, hTri.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have hBlock : ((choiceMatrix R f)ᵀ).toSquareBlock r a = 1 := by
    ext i j
    have hNo : ¬ f j.1 = some i.1 := fun e => by
      have hlt := hEdge j.1 i.1 e
      rw [i.2, j.2] at hlt
      exact lt_irrefl _ hlt
    have hIff : (j.1 = i.1) ↔ (i = j) := ⟨fun e => Subtype.ext e.symm, fun e => by rw [e]⟩
    simp [Matrix.toSquareBlock_def, choiceMatrix, Matrix.transpose_apply, Matrix.one_apply, hNo,
      hIff]
  rw [hBlock, Matrix.det_one]

private lemma det_choice_of_not_reaches (R : Type*) [CommRing R] [IsDomain R] (f : V → Option V)
    (h : ¬ ReachesRoot f) : (choiceMatrix R f).det = 0 := by
  classical
  let Bad : V → Prop := fun i => ∀ m : ℕ, (rootedStep f)^[m] (some i) ≠ none
  obtain ⟨i₀, hi₀⟩ : ∃ i, Bad i := by
    unfold ReachesRoot at h
    push_neg at h
    exact h
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun i => if Bad i then (1 : R) else 0, ?_, ?_⟩
  · intro hZero
    have h0 := congrFun hZero i₀
    simp [hi₀] at h0
  · funext i
    have hSum : ((choiceMatrix R f) *ᵥ fun i => if Bad i then (1 : R) else 0) i =
        (if Bad i then (1 : R) else 0) -
          ∑ j, (if f i = some j then (1 : R) else 0) * (if Bad j then 1 else 0) := by
      simp only [choiceMatrix, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp
    rw [hSum, Pi.zero_apply]
    cases hfi : f i with
    | none =>
      have hGood : ¬ Bad i := fun hb => hb 1 (by simp [rootedStep, hfi])
      simp [hGood]
    | some j =>
      have hIff : Bad i ↔ Bad j := by
        have hStep : rootedStep f (some i) = some j := hfi
        constructor
        · intro hb m hm
          refine hb (m + 1) ?_
          rw [Function.iterate_succ_apply, hStep]
          exact hm
        · intro hb m hm
          cases m with
          | zero => simp at hm
          | succ m =>
            rw [Function.iterate_succ_apply, hStep] at hm
            exact hb m hm
      simp [hIff]

private lemma det_choice_int (f : V → Option V) [Decidable (ReachesRoot f)] :
    (choiceMatrix ℤ f).det = if ReachesRoot f then 1 else 0 := by
  split_ifs with h
  · exact det_choice_of_reaches ℤ f h
  · exact det_choice_of_not_reaches ℤ f h

private lemma det_choice (R : Type*) [CommRing R] (f : V → Option V) [Decidable (ReachesRoot f)] :
    (choiceMatrix R f).det = if ReachesRoot f then 1 else 0 := by
  have hMap : (Int.castRingHom R).mapMatrix (choiceMatrix ℤ f) = choiceMatrix R f := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, choiceMatrix]
    split_ifs <;> simp
  rw [← hMap, ← RingHom.map_det, det_choice_int]
  split_ifs <;> simp

open scoped Classical in
/-- **Directed matrix-tree theorem.** The reduced Laplacian determinant is the sum over edge
choices that carry every vertex to the root of the products of the chosen weights. -/
theorem directed_matrix_tree {R : Type*} [CommRing R] (k : V → Option V → R) :
    (reducedLaplacian k).det =
      ∑ f : V → Option V, if ReachesRoot f then ∏ i, k i (f i) else 0 := by
  let row : V → Option V → V → R := fun i t j =>
    (if i = j then 1 else 0) - (if t = some j then 1 else 0)
  have hRows : reducedLaplacian k = fun i => ∑ t, k i t • row i t := by
    funext i j
    simp only [reducedLaplacian, row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib]
    congr 1
    · split_ifs <;> simp
    · simp
  have hExpand : (reducedLaplacian k).det =
      ∑ f : V → Option V, (∏ i, k i (f i)) * (choiceMatrix R f).det := by
    have hMulti := (Matrix.detRowAlternating (n := V) (R := R)).toMultilinearMap.map_sum
      (fun i t => k i t • row i t)
    have hLeft : (reducedLaplacian k).det =
        (Matrix.detRowAlternating (n := V) (R := R)).toMultilinearMap
          (fun i => ∑ t, k i t • row i t) := by
      rw [hRows]
      rfl
    rw [hLeft, hMulti]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  rw [hExpand]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [det_choice]
  split_ifs <;> simp

end Coelestis.Kinetics
