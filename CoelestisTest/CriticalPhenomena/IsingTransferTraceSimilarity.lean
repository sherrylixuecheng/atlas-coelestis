import Coelestis.CriticalPhenomena.IsingTransferTraceSimilarity
set_option autoImplicit false
open Matrix
namespace Coelestis.CriticalPhenomena
example {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Matrix.trace (1 * A * 1) = Matrix.trace A := by
  apply ising_trace_similarity A 1 1 <;> simp
end Coelestis.CriticalPhenomena

namespace TSTest
open Coelestis.CriticalPhenomena Matrix

private theorem hl : !![(1 : ℝ), -1; 0, 1] * !![1, 1; 0, 1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private theorem hr : !![(1 : ℝ), 1; 0, 1] * !![1, -1; 0, 1] = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

-- Shear similarity of A = [[1,2],[3,4]] by [[1,1],[0,1]]: trace 1 + 4 = 5.
example : Matrix.trace (!![(1 : ℝ), 1; 0, 1] * !![1, 2; 3, 4] * !![1, -1; 0, 1]) = 5 := by
  rw [ising_trace_similarity _ _ _ hl hr]
  simp [Matrix.trace_fin_two]
  norm_num

end TSTest
