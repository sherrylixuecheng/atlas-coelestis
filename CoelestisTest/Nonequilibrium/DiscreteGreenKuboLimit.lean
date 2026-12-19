import Coelestis.Nonequilibrium.DiscreteGreenKuboLimit

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Filter Finset
open scoped Topology

-- A zero correlation at strictly positive lags with C(0) = 6 and dt = 1 gives D = 1.
example : Tendsto (fun n : ℕ => (6 * (n : ℝ)) / (6 * n)) atTop (𝓝 (1 : ℝ)) := by
  let C : ℕ → ℝ := fun k => if k = 0 then 6 else 0
  have hC : Summable (fun k => ‖C k‖) := by
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro k hk
    simp [C, show k ≠ 0 by simpa using hk]
  have hMSD (n : ℕ) :
      6 * (n : ℝ) = 1 ^ 2 * ((n : ℝ) * C 0 +
        2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k) := by
    have hZero : (∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      simp [C, Nat.ne_of_gt (mem_Ico.mp hk).1]
    rw [hZero]
    simp [C, mul_comm]
  have h := discrete_green_kubo_einstein_limit (fun n => 6 * (n : ℝ)) C (by norm_num) hC hMSD
  have hZero (k : ℕ) : (if 1 ≤ k then C k else 0) = 0 := by
    split
    next hk => simp [C, Nat.ne_of_gt hk]
    next => rfl
  rw [show (∑' k, if 1 ≤ k then C k else 0) = 0 by simp [hZero]] at h
  norm_num [C] at h ⊢
  exact h

end Coelestis.Nonequilibrium
