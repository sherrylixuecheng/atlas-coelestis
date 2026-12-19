import Coelestis.Kinetics.CyclicTreeCofactor

/-! # The root-deleted cofactor of a three-cycle multiplies rates 1 and 2. -/
namespace CoelestisTest.Kinetics

open Coelestis.Kinetics Matrix

example :
    ((cycleLaplacian (n := 2) (fun i ↦ (i.val : ℝ) + 1)).submatrix Fin.castSucc Fin.castSucc).det = 2 := by
  rw [cycle_tree_cofactor]
  norm_num [Fin.prod_univ_two]

end CoelestisTest.Kinetics
