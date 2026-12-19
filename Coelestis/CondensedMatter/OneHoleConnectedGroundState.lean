import Coelestis.CondensedMatter.OneHoleGroundState
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum

/-!
# CD-11 · Connected sign-definite hopping and ground-state uniqueness

In a connected positive-hopping graph the nonnegative terms of the
ground-state transform force neighboring amplitude ratios to coincide.
This proves uniqueness of the ground-state ray in the real configuration
sector given a positive eigenvector. The Hubbard projection, existence of
the positive saturated-spin eigenvector, and connectivity in physical
lattice sectors require separate arguments.
-/

open scoped BigOperators

set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- A minimizing configuration in a connected sign-definite real hopping
sector has a constant amplitude ratio relative to the positive
ground-state vector. -/
theorem oneHole_connected_ground_state_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → ι → ℝ) (p : ι → ℝ) (k : ℝ)
    (hsym : ∀ i j, W i j = W j i) (hW : ∀ i j, 0 ≤ W i j)
    (hp : ∀ i, 0 < p i) (heigen : ∀ i, ∑ j, W i j * p j = k * p i)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < W a b) i j)
    (r : ι → ℝ)
    (heq : k * (∑ i, (p i * r i) ^ 2) =
      ∑ i, ∑ j, W i j * (p i * r i) * (p j * r j)) :
    ∃ c : ℝ, ∀ i, r i = c := by
  classical
  have hsum := (oneHole_groundState_transform W p k hsym hW hp heigen r).1
  rw [heq, sub_self, mul_zero] at hsum
  let e : ι → ι → ℝ := fun i j => W i j * p i * p j * (r i - r j) ^ 2
  have hnonneg (i j : ι) : 0 ≤ e i j := by
    dsimp [e]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hW i j) (hp i).le) (hp j).le) (sq_nonneg _)
  have hedge (i j : ι) (hij : 0 < W i j) : r i = r j := by
    have hi : (∑ j, e i j) ≤ ∑ a, ∑ b, e a b :=
      Finset.single_le_sum (f := fun a => ∑ b, e a b)
        (fun a _ => Finset.sum_nonneg (fun b _ => hnonneg a b)) (Finset.mem_univ i)
    have hj : e i j ≤ ∑ b, e i b :=
      Finset.single_le_sum (f := e i) (fun b _ => hnonneg i b) (Finset.mem_univ j)
    have htotal : ∑ a, ∑ b, e a b = 0 := hsum.symm
    have hz := le_antisymm ((hj.trans hi).trans_eq htotal) (hnonneg i j)
    have hs : (r i - r j) ^ 2 = 0 :=
      (mul_eq_zero.mp hz).resolve_left (mul_pos (mul_pos hij (hp i)) (hp j)).ne'
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).1 hs)
  have hpath {a b : ι} (hab : Relation.ReflTransGen (fun i j => 0 < W i j) a b) :
      r a = r b := by
    induction hab with
    | refl => rfl
    | tail _ hj ih => exact ih.trans (hedge _ _ hj)
  let o : ι := Classical.choice inferInstance
  exact ⟨r o, fun i => hpath (hconnected i o)⟩

end Coelestis.CondensedMatter
