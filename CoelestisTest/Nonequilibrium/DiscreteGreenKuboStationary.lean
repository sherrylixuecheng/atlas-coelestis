import Coelestis.Nonequilibrium.DiscreteGreenKuboStationary

/-!
# Tests for the stationary discrete Einstein–Green–Kubo relation (NE-31)

* Known answer: for `C ≡ 1` and `n = 3` the lag double sum counts `9 = 3 + 2·(2 + 1)` pairs.
* Non-vacuity: the ballistic process `v_i ≡ 1` on a one-point probability space has finite second
  moments and is stationary with `C_k = 1`, so the triangular identity applies and gives
  `MSD_3 = 9 dt²`.
-/

namespace Coelestis.Nonequilibrium.Test

open Coelestis.Nonequilibrium Finset MeasureTheory

/-- Known answer: the lag double sum for `C ≡ 1`, `n = 3`, evaluated directly, is `9`. -/
example : ∑ i ∈ range 3, ∑ j ∈ range 3, (fun _ : ℕ => (1 : ℝ)) (Nat.dist i j) = 9 := by
  norm_num

/-- Known answer: the triangular right-hand side for `C ≡ 1`, `n = 3`, is also `9`. -/
example : ((3 : ℕ) : ℝ) * 1 + 2 * ∑ k ∈ Ico (1 : ℕ) 3, (((3 : ℕ) : ℝ) - (k : ℝ)) * 1 = 9 := by
  rw [sum_Ico_eq_sum_range]
  norm_num [sum_range_succ]

/-- Non-vacuity witness: the ballistic process on a one-point space satisfies `hL2` and
`hStat`, and the derived identity gives `MSD_3 = 9 dt²`. -/
example (dt : ℝ) :
    ∫ ω, ‖dt • ∑ i ∈ range 3, (fun (_ : ℕ) (_ : Unit) => (1 : ℝ)) i ω‖ ^ 2
        ∂(Measure.dirac ())
      = dt ^ 2 * (((3 : ℕ) : ℝ) * 1 + 2 * ∑ k ∈ Ico (1 : ℕ) 3, (((3 : ℕ) : ℝ) - (k : ℝ)) * 1) :=
  stationary_msd_triangular (P := Measure.dirac ()) (fun _ _ => (1 : ℝ)) (fun _ => 1) dt
    (fun _ => memLp_const 1) (fun _ _ => by simp) 3

end Coelestis.Nonequilibrium.Test
