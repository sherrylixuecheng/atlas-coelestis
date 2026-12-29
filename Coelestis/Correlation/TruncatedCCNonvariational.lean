import FQChem.StatePrep.PerturbationTheory.CoupledCluster
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic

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

Proof by GPT-6.2 Sol medium.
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
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [truncCCHamiltonian]

/-- The similarity-transformed Hamiltonian. The zeros in the first column are the two
singles-projected amplitude equations. -/
theorem truncCC_transformed : transformed truncCCHamiltonian truncCCCluster =
    !![-1, 1, 1, 0; 0, 3 / 2, -(1 / 2), 2; 0, 1 / 2, 3 / 2, 0;
      7 / 4, -(9 / 4), -(19 / 4), 11] := by
  have hNil : truncCCCluster ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [truncCCCluster, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]
  have hNegNil : (-truncCCCluster) ^ 3 = 0 := by
    rw [(by decide : Odd 3).neg_pow, hNil, neg_zero]
  have hTruncate (T : Matrix (Fin 4) (Fin 4) ℂ) (hT : T ^ 3 = 0) :
      exp T = 1 + T + (1 / 2 : ℂ) • T ^ 2 := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    change (∑' k : ℕ, ((k.factorial : ℕ) : ℂ)⁻¹ • T ^ k) = _
    rw [tsum_eq_sum (s := Finset.range 3)]
    · norm_num [Finset.sum_range_succ, Nat.factorial]
    · intro k hk
      have hge : 3 ≤ k := by simpa [Finset.mem_range, not_lt] using hk
      rw [← Nat.add_sub_of_le hge, pow_add, hT, zero_mul, smul_zero]
  rw [transformed, hTruncate _ hNegNil, hTruncate _ hNil]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [truncCCCluster, truncCCHamiltonian, pow_succ, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]

/-- Singles amplitude equations hold and the projected energy is `-1`. -/
theorem truncCC_equations :
    transformed truncCCHamiltonian truncCCCluster 1 0 = 0 ∧
    transformed truncCCHamiltonian truncCCCluster 2 0 = 0 ∧
    transformed truncCCHamiltonian truncCCCluster 0 0 = -1 := by
  rw [truncCC_transformed]
  norm_num

/-- Every nonzero real vector has expectation value strictly above the projected energy. -/
theorem truncCC_energy_below_expectation (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    -(v ⬝ᵥ v) < v ⬝ᵥ (truncCCReal *ᵥ v) := by
  have hIdentity :
      (v ⬝ᵥ (truncCCReal *ᵥ v)) + (v ⬝ᵥ v) =
        (v 0 + v 1 + v 2) ^ 2 + (v 2 - v 1) ^ 2 + (v 1 + 2 * v 3) ^ 2 + 7 * (v 3) ^ 2 := by
    simp [truncCCReal, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  by_contra! h
  have h₀ : v 0 + v 1 + v 2 = 0 := by
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (v 0 + v 1 + v 2), sq_nonneg (v 2 - v 1), sq_nonneg (v 1 + 2 * v 3),
      sq_nonneg (v 3)]
  have h₁ : v 2 - v 1 = 0 := by
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (v 2 - v 1), sq_nonneg (v 1 + 2 * v 3), sq_nonneg (v 3)]
  have h₂ : v 1 + 2 * v 3 = 0 := by
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (v 1 + 2 * v 3), sq_nonneg (v 3)]
  have h₃ : v 3 = 0 := by
    apply sq_eq_zero_iff.mp
    nlinarith [sq_nonneg (v 3)]
  apply hv
  funext i
  have hv₀ : v 0 = 0 := by linarith
  have hv₁ : v 1 = 0 := by linarith
  have hv₂ : v 2 = 0 := by linarith
  fin_cases i
  · exact hv₀
  · exact hv₁
  · exact hv₂
  · exact h₃

end Coelestis.Correlation
