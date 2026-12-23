import Coelestis.CriticalPhenomena.KramersWannier

/-!
# Tests for CP-04 · Kramers–Wannier duality map

1. **The hypotheses can hold together**: `K = 1` satisfies `0 < K`, and then its dual is positive
   and `sinh 2 · sinh 2K* = 1`.
2. **Known answer**: `K = ½ log 3` has `e^{−2K} = 1/3`, so `K* = ½ log((4/3)/(2/3)) = ½ log 2`; by
   the involution the dual of `½ log 2` is `½ log 3`, and `tanh(½ log 2) = 1/3`.
3. **Known answer**: at the self-dual point `e^{−2K_c} = 1/(1 + √2) = √2 − 1`, so
   `tanh K_c = √2 − 1`, and `K_c` is its own dual.
-/

namespace Coelestis.CriticalPhenomena.Test

open Coelestis.CriticalPhenomena

/-- Test 1: the hypothesis `0 < K` holds at `K = 1`, and the theorems apply. -/
example : (0 : ℝ) < 1 ∧ 0 < dualCoupling 1 ∧
    Real.sinh (2 * 1) * Real.sinh (2 * dualCoupling 1) = 1 :=
  ⟨one_pos, dualCoupling_pos one_pos, sinh_two_mul_dualCoupling one_pos⟩

private theorem half_log_three_pos : (0 : ℝ) < Real.log 3 / 2 := by
  have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); positivity

/-- Test 2: the dual of `½ log 3` is `½ log 2`, computed from the definition. -/
private theorem dualCoupling_half_log_three : dualCoupling (Real.log 3 / 2) = Real.log 2 / 2 := by
  have hExp : Real.exp (-2 * (Real.log 3 / 2)) = 1 / 3 := by
    rw [show -2 * (Real.log 3 / 2) = -Real.log 3 by ring, Real.exp_neg,
      Real.exp_log (by norm_num)]
    norm_num
  unfold dualCoupling
  rw [hExp]
  norm_num
  ring

/-- Test 2, through the involution: the dual of `½ log 2` is `½ log 3`. -/
example : dualCoupling (Real.log 2 / 2) = Real.log 3 / 2 := by
  rw [← dualCoupling_half_log_three, dualCoupling_dualCoupling half_log_three_pos]

/-- Test 2, through the defining relation: `tanh(½ log 2) = e^{−log 3} = 1/3`. -/
example : Real.tanh (Real.log 2 / 2) = 1 / 3 := by
  rw [← dualCoupling_half_log_three, tanh_dualCoupling half_log_three_pos,
    show -2 * (Real.log 3 / 2) = -Real.log 3 by ring, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- Test 3: `e^{−2K_c} = √2 − 1`. -/
private theorem exp_neg_two_criticalCoupling : Real.exp (-2 * criticalCoupling) = Real.sqrt 2 - 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rw [show -2 * criticalCoupling = -Real.log (1 + Real.sqrt 2) by unfold criticalCoupling; ring,
    Real.exp_neg, Real.exp_log (by positivity)]
  rw [inv_eq_iff_eq_inv, eq_comm, inv_eq_iff_eq_inv]
  field_simp
  nlinarith [hs]

/-- Test 3: `K_c` is self-dual, and `tanh K_c = √2 − 1`. -/
example : dualCoupling criticalCoupling = criticalCoupling ∧
    Real.tanh criticalCoupling = Real.sqrt 2 - 1 := by
  have hFix : dualCoupling criticalCoupling = criticalCoupling :=
    (dualCoupling_eq_self_iff_eq_criticalCoupling criticalCoupling_pos).mpr rfl
  refine ⟨hFix, ?_⟩
  conv_lhs => rw [← hFix]
  rw [tanh_dualCoupling criticalCoupling_pos, exp_neg_two_criticalCoupling]

end Coelestis.CriticalPhenomena.Test
