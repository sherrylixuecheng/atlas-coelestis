import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Long-time discrete Einstein–Green–Kubo relation (NE-31)

For stationary sampled velocities with time step dt, assume the ensemble MSD and
the lag VACF satisfy the triangular summation identity. Absolute summability of the
VACF justifies passing the limit through the triangular weights, which are bounded by
one and tend to one at each positive lag. The three-dimensional Einstein normalization
then yields the discrete Green–Kubo sum. The fixed periodic-record identity and statistical
convergence of estimators from sampled trajectories concern different hypotheses.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Filter Finset
open scoped Topology

/-- An absolutely summable discrete VACF gives the long-time three-dimensional Einstein limit. -/
theorem discrete_green_kubo_einstein_limit (MSD C : ℕ → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (hSummable : Summable (fun k => ‖C k‖))
    (hIdentity : ∀ n : ℕ,
      MSD n = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) :
    Tendsto (fun n : ℕ => MSD n / (6 * dt * n)) atTop
      (𝓝 (dt / 6 * (C 0 + 2 * ∑' k, if 1 ≤ k then C k else 0))) := by
  let f (n k : ℕ) : ℝ :=
    if k ∈ Ico 1 n then (1 - (k : ℝ) / n) * C k else 0
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hLag (k : ℕ) : Tendsto (fun n => f n k) atTop (𝓝 (if 1 ≤ k then C k else 0)) := by
    by_cases hk : 1 ≤ k
    · rw [ite_eq_left hk]
      have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hWeight : Tendsto (fun n : ℕ => (1 - (k : ℝ) / n) * C k) atTop (𝓝 (C k)) := by
        simpa only [div_eq_mul_inv, mul_zero, sub_zero, one_mul] using
          (hOne.sub (hInv.const_mul (k : ℝ))).mul_const (C k)
      refine hWeight.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      simp [f, hk, hn]
    · simp [f, hk]
  have hBound : ∀ᶠ n in atTop, ∀ k, ‖f n k‖ ≤ ‖C k‖ := by
    refine Eventually.of_forall fun n k => ?_
    by_cases hk : k ∈ Ico 1 n
    · have hn : 0 < (n : ℝ) :=
        Nat.cast_pos.mpr (Nat.zero_lt_of_lt (mem_Ico.mp hk).2)
      have hWeight0 : 0 ≤ 1 - (k : ℝ) / n := sub_nonneg.mpr
        (div_le_one hn |>.mpr (Nat.cast_le.mpr (mem_Ico.mp hk).2.le))
      have hWeight1 : 1 - (k : ℝ) / n ≤ 1 := sub_le_self _ (by positivity)
      simp only [f, ite_eq_left hk, norm_mul, Real.norm_of_nonneg hWeight0]
      exact mul_le_of_le_one_left (norm_nonneg _) hWeight1
    · simp only [f, ite_eq_right hk, norm_zero, norm_nonneg]
  have hLim := tendsto_tsum_of_dominated_convergence hSummable hLag hBound
  have hLimit := ((hLim.const_mul (2 : ℝ)).const_add (C 0)).const_mul (dt / 6)
  refine hLimit.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hFin : (∑' k, f n k) = ∑ k ∈ Ico 1 n, (1 - (k : ℝ) / n) * C k := by
    rw [tsum_eq_sum (s := Ico 1 n)]
    · exact sum_congr rfl fun k hk => ite_eq_left hk
    · intro k hk
      exact ite_eq_right hk
  rw [hFin, hIdentity, show (∑ k ∈ Ico 1 n, (1 - (k : ℝ) / n) * C k) =
    (∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k) / n by
      rw [sum_div]
      exact sum_congr rfl fun k _ => by field_simp]
  field_simp

end Coelestis.Nonequilibrium
