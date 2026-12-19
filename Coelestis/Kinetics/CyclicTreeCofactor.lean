import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum

/-!
# KN-27 · Reduced kinetic Laplacian determinant of a directed cycle

Number the complexes around an oriented cycle. Each row of the negative
row-source kinetic generator has the outgoing rate on its diagonal and
that rate with a minus sign at its successor. Delete the last complex,
so the unique cycle wraps only through the deleted row. The reduced
matrix is upper triangular and its determinant is the product of all
retained rates, the weight of the directed tree toward the deleted root.
-/
namespace Coelestis.Kinetics

open Matrix

/-- Negative row-source generator of a cyclic graph with n+1 vertices. -/
def cycleLaplacian {n : ℕ} (k : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j ↦ if i = j then k i else if (i.val + 1) % (n + 1) = j.val then -k i else 0

/-- The last-root principal cofactor is the weight of the unique rooted path. -/
theorem cycle_tree_cofactor {n : ℕ} (k : Fin (n + 1) → ℝ) :
    ((cycleLaplacian k).submatrix Fin.castSucc Fin.castSucc).det =
      ∏ i : Fin n, k i.castSucc := by
  have ht : ((cycleLaplacian k).submatrix Fin.castSucc Fin.castSucc).IsUpperTriangular := by
    intro i j hij
    have hv : j.val < i.val := hij
    have hi : i.val + 1 < n + 1 := by omega
    have hne : i.castSucc ≠ j.castSucc := fun h ↦ (ne_of_lt hv) (congrArg Fin.val h).symm
    have hNext : i.val + 1 ≠ j.val := by omega
    simp [cycleLaplacian, hne, Nat.mod_eq_of_lt hi, hNext]
  rw [det_of_isUpperTriangular ht]
  simp [cycleLaplacian]

end Coelestis.Kinetics
