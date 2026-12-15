import AllPowers
import Identity
import Mathlib.Tactic.LinearCombination

namespace PC621Identity

theorem choose_eq_halfChoose (m j : ℕ) :
    Ring.choose ((m:ℚ)/2) j = PC621.halfChoose m j := by
  induction j with
  | zero => simp [PC621.halfChoose]
  | succ j ih =>
    have H := Ring.choose_smul_choose ((m:ℚ)/2) (n:=j+1) (k:=j) (by omega)
    simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at H
    rw [PC621.halfChoose, ← ih, eq_div_iff (by positivity)]
    linear_combination 2 * H

theorem convolution_eq_frozen (m l t : ℕ) (ht : 2*t ≤ m) :
    convolution m l t = PC621.expanded m l t := by
  rw [polynomial_identity m l t ht]
  unfold positiveForm PC621.expanded
  apply Finset.sum_congr rfl
  intro j hj
  rw [choose_eq_halfChoose]
  have hg (M h : ℕ) : gap M h = PC621.gap M h := by cases h <;> rfl
  rw [hg]

theorem physical_convolution (n l p : ℕ) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    (∀ t, 0 ≤ (convolution (2*l+n+2*t-2) l t).coeff p) ∧
    0 < (convolution (2*l+n+2*(p-1)-2) l (p-1)).coeff p := by
  have H := PC621.physical_polynomial n l p hn hp
  constructor
  · intro t
    rw [convolution_eq_frozen _ _ _ (by omega)]
    exact H.1 t
  · rw [convolution_eq_frozen _ _ _ (by omega)]
    exact H.2

#print axioms physical_convolution
end PC621Identity
