import Coelestis.Nonequilibrium.GreenKuboCesaro

/-!
# Tests for the Cesaro form of the Einstein-Green-Kubo limit (NE-11, NE-31)

Known answers: lag sums of a constant autocorrelation, the ballistic displacement of a constant
velocity, and the uncorrelated case. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium.Test

open Filter Finset
open scoped Topology RealInnerProductSpace

/-- Three positive lags of unit correlation sum to three. -/
example : lagPartialSum (fun _ => (1 : ℝ)) 3 = 3 := by
  simp [lagPartialSum]

/-- A constant unit velocity is stationary, and four steps give displacement squared sixteen. -/
example : ‖(1 : ℝ) • ∑ _i ∈ range 4, (1 : ℝ)‖ ^ 2 = 16 := by
  norm_num

/-- The stationarity hypothesis of the displacement identity is satisfiable. -/
example (n : ℕ) : ‖(1 : ℝ) • ∑ _i ∈ range n, (1 : ℝ)‖ ^ 2 =
    (1 : ℝ) ^ 2 * ((n : ℝ) * 1 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * 1) :=
  stationary_displacement_msd (fun _ => (1 : ℝ)) (fun _ => 1) 1 (fun _ _ => by simp) n

/-- Uncorrelated velocities: the partial sums vanish and the limit is `dt C 0 / 6`. -/
example : Tendsto (fun n : ℕ => (n : ℝ) / (6 * 1 * n)) atTop
    (𝓝 (1 / 6 * ((if (0 : ℕ) = 0 then (1 : ℝ) else 0) + 2 * 0))) := by
  have hLag (n : ℕ) : ∀ k ∈ Ico 1 n, ((n : ℝ) - k) * (if k = 0 then (1 : ℝ) else 0) = 0 := by
    intro k hk
    have hk' : k ≠ 0 := by have := (mem_Ico.mp hk).1; omega
    simp [hk']
  refine green_kubo_limit_of_convergent (fun n => (n : ℝ)) (fun k => if k = 0 then 1 else 0)
    one_pos (fun n => ?_) ?_
  · rw [sum_congr rfl (hLag n)]
    simp
  · refine tendsto_const_nhds.congr fun j => ?_
    symm
    refine sum_eq_zero fun k hk => ?_
    have hk' : k ≠ 0 := by have := (mem_Ico.mp hk).1; omega
    simp [hk']

end Coelestis.Nonequilibrium.Test
