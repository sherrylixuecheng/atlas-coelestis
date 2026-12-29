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

Catalogue id: KN-14. Proof author: GPT-6.2 Sol medium.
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

open scoped Classical in
/-- **Directed matrix-tree theorem.** The reduced Laplacian determinant is the sum over edge
choices that carry every vertex to the root of the products of the chosen weights. -/
theorem directed_matrix_tree {R : Type*} [CommRing R] (k : V → Option V → R) :
    (reducedLaplacian k).det =
      ∑ f : V → Option V, if ReachesRoot f then ∏ i, k i (f i) else 0 := by
  classical
  let edge (i : V) (t : Option V) (j : V) : R :=
    (if i = j then 1 else 0) - (if t = some j then 1 else 0)
  let B (f : V → Option V) : Matrix V V R := fun i => edge i (f i)
  have hLap : reducedLaplacian k = fun i => ∑ t, k i t • edge i t := by
    ext i j
    simp only [reducedLaplacian, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edge,
      mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, show (∑ t, k i t * (if t = some j then 1 else 0)) = k i (some j) by
      rw [Finset.sum_eq_single (some j)]
      · simp
      · intro t ht h
        simp [h]
      · simp]
    split_ifs <;> simp
  let detRows := (Matrix.detRowAlternating : (V → R) [⋀^V]→ₗ[R] R).toMultilinearMap
  change detRows (reducedLaplacian k) = _
  rw [hLap, detRows.map_sum]
  simp_rw [detRows.map_smul_univ, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro f hf
  change (∏ i, k i (f i)) * (B f).det = _
  let exit (i : V) := ∃ m, (rootedStep f)^[m] (some i) = none
  have hNext (i j : V) (h : f i = some j) : exit i ↔ exit j := by
    constructor
    · rintro ⟨m, hm⟩
      cases m with
      | zero => simp at hm
      | succ m =>
          exact ⟨m, by simpa only [Function.iterate_succ_apply, rootedStep, Option.bind_some, h] using hm⟩
    · rintro ⟨m, hm⟩
      exact ⟨m + 1, by simpa only [Function.iterate_succ_apply, rootedStep, Option.bind_some, h] using hm⟩
  split_ifs with hRoot
  · let d (i : V) := Nat.find (hRoot i)
    have hDecrease (i j : V) (h : f i = some j) : d j < d i := by
      have hm := Nat.find_spec (hRoot i)
      change (rootedStep f)^[d i] (some i) = none at hm
      cases he : d i with
      | zero => rw [he] at hm; simp at hm
      | succ m =>
          rw [he, Function.iterate_succ_apply] at hm
          have hHit : (rootedStep f)^[m] (some j) = none := by
            simpa only [rootedStep, Option.bind_some, h] using hm
          exact Nat.lt_succ_of_le (Nat.find_min' (hRoot j) hHit)
    have hDiag (i : V) : B f i i = 1 := by
      have hNe : f i ≠ some i := fun h => (lt_irrefl (d i)) (hDecrease i i h)
      simp [B, edge, hNe]
    have hOther (σ : Equiv.Perm V) (hσ : σ ≠ 1) : ∃ i, B f (σ i) i = 0 := by
      by_contra! hNonzero
      have hOrder (i : V) : d i ≤ d (σ i) := by
        by_cases h : σ i = i
        · rw [h]
        · have hChoice : f (σ i) = some i := by
            by_contra hBad
            exact hNonzero i (by simp [B, edge, h, hBad])
          exact (hDecrease (σ i) i hChoice).le
      have hMoved : ∃ i, σ i ≠ i := by
        by_contra! he
        exact hσ (Equiv.ext he)
      obtain ⟨i, hi⟩ := hMoved
      have hChoice : f (σ i) = some i := by
        by_contra he
        exact hNonzero i (by simp [B, edge, hi, he])
      have hLt : (∑ i : V, d i) < ∑ i : V, d (σ i) :=
        Finset.sum_lt_sum (fun j _ => hOrder j) ⟨i, Finset.mem_univ _, hDecrease _ _ hChoice⟩
      exact (Equiv.sum_comp σ d).symm.not_lt hLt
    have hDet : (B f).det = 1 := by
      rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm V)]
      · simp [hDiag]
      · intro σ hσ hNe
        obtain ⟨i, hi⟩ := hOther σ hNe
        have hProd : (∏ j : V, B f (σ j) j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hi
        simpa only [hProd, smul_zero]
      · simp
    rw [hDet, mul_one]
  · let y (i : V) : R := if exit i then 0 else 1
    have hStep (i : V) : ∑ j : V, (if f i = some j then (1 : R) else 0) * y j = y i := by
      cases h : f i with
      | none =>
          have hi : exit i := ⟨1, by simp [rootedStep, h]⟩
          simp [h, y, hi]
      | some j =>
          rw [Finset.sum_eq_single j]
          · simp [h, y, hNext i j h]
          · intro l hl hNe
            simp [h, Ne.symm hNe]
          · simp
    have hKill : B f *ᵥ y = 0 := by
      funext i
      simp only [Matrix.mulVec, dotProduct, B, edge, sub_mul, Finset.sum_sub_distrib,
        Pi.zero_apply, hStep]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hNe
        simp [Ne.symm hNe]
      · simp
    have hAnnihilates : (B f).det • y = 0 := by
      rw [← Matrix.one_mulVec y, ← Matrix.smul_mulVec, ← Matrix.adjugate_mul,
        ← Matrix.mulVec_mulVec, hKill, Matrix.mulVec_zero]
    unfold ReachesRoot at hRoot
    push Not at hRoot
    obtain ⟨i, hi⟩ := hRoot
    have hNoExit : ¬ exit i := fun h => by obtain ⟨m, hm⟩ := h; exact hi m hm
    have hDet : (B f).det = 0 := by
      have hAt := congrFun hAnnihilates i
      simpa [y, hNoExit, smul_eq_mul] using hAt
    rw [hDet, mul_zero]

end Coelestis.Kinetics
