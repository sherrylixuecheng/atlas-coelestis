import Coelestis.CriticalPhenomena.IsingTransferTracePowerSimilarity
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena
example {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (n : ℕ) :
    Matrix.trace ((1 * A * 1) ^ n) = Matrix.trace (A ^ n) := by
  apply ising_trace_power_similarity A 1 1 <;> simp
end Coelestis.CriticalPhenomena

namespace TSTest
open Coelestis.CriticalPhenomena Matrix

private theorem hl : !![(1 : ℝ), -1; 0, 1] * !![1, 1; 0, 1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private theorem hr : !![(1 : ℝ), 1; 0, 1] * !![1, -1; 0, 1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

-- Shear similarity of A = [[1,2],[3,4]]: A² = [[7,10],[15,22]], trace 29.
example : Matrix.trace ((!![(1 : ℝ), 1; 0, 1] * !![1, 2; 3, 4] * !![1, -1; 0, 1]) ^ 2) = 29 := by
  rw [ising_trace_power_similarity _ _ _ hl hr]
  simp [sq, Matrix.trace_fin_two]
  norm_num

end TSTest
