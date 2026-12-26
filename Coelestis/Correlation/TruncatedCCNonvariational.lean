import FQChem.StatePrep.PerturbationTheory.CoupledCluster
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CR-08 · Truncated coupled-cluster energies are not variational

Basis: reference, two single excitations, their double excitation. The Hamiltonian is real
symmetric; the cluster operator `T = -(X₁ + X₂) / 2` contains single excitations only and
satisfies both singles-projected amplitude equations. The projected energy is `-1`, strictly
below every expectation value of the Hamiltonian on real unit vectors, because `H + 1` is a sum
of squares. The residual on the omitted double excitation is `7 / 4`, so the full
coupled-cluster equations fail, as they must.

Proof idea: `T³ = 0`, so the exponential is a quadratic polynomial and the transformed matrix is
explicit; complete squares for `H + 1`.

Not covered: size-consistency (`CR-10`) and error bounds for truncated theories.
Catalogue id CR-08.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix FQChem.VariationalMethods NormedSpace

/-- The real symmetric Hamiltonian in the basis reference, single 1, single 2, double. -/
def truncCCReal : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 1, 0; 1, 2, 0, 2; 1, 0, 1, 0; 0, 2, 0, 10]

/-- The same Hamiltonian with complex entries. -/
def truncCCHamiltonian : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 1, 0; 1, 2, 0, 2; 1, 0, 1, 0; 0, 2, 0, 10]

/-- Single excitations of two independent modes, each with amplitude `-1/2`. -/
noncomputable def truncCCCluster : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; -(1 / 2), 0, 0, 0; -(1 / 2), 0, 0, 0; 0, -(1 / 2), -(1 / 2), 0]

/-- The Hamiltonian is Hermitian. -/
theorem truncCCHamiltonian_isHermitian : truncCCHamiltonian.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [truncCCHamiltonian, Matrix.conjTranspose_apply]

private theorem exp_of_cube_eq_zero (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A ^ 3 = 0) :
    exp A = 1 + A + (2 : ℂ)⁻¹ • A ^ 2 := by
  have hPow : ∀ n, 3 ≤ n → A ^ n = 0 := fun n hn => by
    rw [← Nat.add_sub_cancel' hn, pow_add, hA, zero_mul]
  rw [congrFun (exp_eq_tsum ℂ) A, tsum_eq_sum (s := Finset.range 3) (fun n hn => by
    rw [hPow n (by simp at hn; omega), smul_zero])]
  simp [Finset.sum_range_succ, Nat.factorial]

private theorem cluster_sq : truncCCCluster ^ 2 =
    !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 1 / 2, 0, 0, 0] := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [truncCCCluster, Matrix.mul_apply, Fin.sum_univ_four]

private theorem cluster_cube : truncCCCluster ^ 3 = 0 := by
  rw [pow_succ, cluster_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [truncCCCluster, Matrix.mul_apply, Fin.sum_univ_four]

private theorem exp_cluster : exp truncCCCluster =
    !![1, 0, 0, 0; -(1 / 2), 1, 0, 0; -(1 / 2), 0, 1, 0; 1 / 4, -(1 / 2), -(1 / 2), 1] := by
  rw [exp_of_cube_eq_zero _ cluster_cube, cluster_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [truncCCCluster, Matrix.one_apply]

private theorem exp_neg_cluster : exp (-truncCCCluster) =
    !![1, 0, 0, 0; 1 / 2, 1, 0, 0; 1 / 2, 0, 1, 0; 1 / 4, 1 / 2, 1 / 2, 1] := by
  have hSq : (-truncCCCluster) ^ 2 = truncCCCluster ^ 2 := by rw [neg_sq]
  have hCube : (-truncCCCluster) ^ 3 = 0 := by
    rw [pow_succ, hSq, mul_neg, ← pow_succ, cluster_cube, neg_zero]
  rw [exp_of_cube_eq_zero _ hCube, hSq, cluster_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [truncCCCluster, Matrix.one_apply]

/-- The similarity-transformed Hamiltonian. The zeros in the first column are the two
singles-projected amplitude equations. -/
theorem truncCC_transformed : transformed truncCCHamiltonian truncCCCluster =
    !![-1, 1, 1, 0; 0, 3 / 2, -(1 / 2), 2; 0, 1 / 2, 3 / 2, 0;
      7 / 4, -(9 / 4), -(19 / 4), 11] := by
  rw [transformed, exp_cluster, exp_neg_cluster]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [truncCCHamiltonian, Matrix.mul_apply, Fin.sum_univ_four]

/-- Singles amplitude equations hold and the projected energy is `-1`. -/
theorem truncCC_equations :
    transformed truncCCHamiltonian truncCCCluster 1 0 = 0 ∧
    transformed truncCCHamiltonian truncCCCluster 2 0 = 0 ∧
    transformed truncCCHamiltonian truncCCCluster 0 0 = -1 := by
  rw [truncCC_transformed]
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Every nonzero real vector has expectation value strictly above the projected energy. -/
theorem truncCC_energy_below_expectation (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    -(v ⬝ᵥ v) < v ⬝ᵥ (truncCCReal *ᵥ v) := by
  have hdiff : v ⬝ᵥ (truncCCReal *ᵥ v) + v ⬝ᵥ v =
      (v 0 + v 1 + v 2) ^ 2 + 2 * (v 1 - v 2 / 2 + v 3) ^ 2 +
        (v 2 + 2 * v 3) ^ 2 / 2 + 7 * v 3 ^ 2 := by
    simp [truncCCReal, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  have h1 := sq_nonneg (v 0 + v 1 + v 2)
  have h2 := sq_nonneg (v 1 - v 2 / 2 + v 3)
  have h3 := sq_nonneg (v 2 + 2 * v 3)
  have h4 := sq_nonneg (v 3)
  by_contra hle
  have hsum : (v 0 + v 1 + v 2) ^ 2 + 2 * (v 1 - v 2 / 2 + v 3) ^ 2 +
      (v 2 + 2 * v 3) ^ 2 / 2 + 7 * v 3 ^ 2 ≤ 0 := by
    rw [← hdiff]
    linarith [not_lt.mp hle]
  have z3 : v 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have z2 : v 2 + 2 * v 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have z1 : v 1 - v 2 / 2 + v 3 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  have z0 : v 0 + v 1 + v 2 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
  apply hv
  funext i
  fin_cases i <;> simp <;> linarith

end Coelestis.Correlation
