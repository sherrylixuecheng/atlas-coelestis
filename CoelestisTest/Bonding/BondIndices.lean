import Coelestis.Bonding.BondIndices
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for CB-13 · Wiberg and Mayer bond indices

Minimal-basis H₂ as in the CB-12 tests: two normalized real 1s orbitals, one per atom, with overlap
`s = 1/2`, so `S = [[1, 1/2], [1/2, 1]]`, and the closed-shell bonding density matrix
`P = (2/3)·J` (`J` the all-ones matrix). Then `P S = J`.

1. **The hypotheses can hold together**: `P` is symmetric, `(P S)² = 2 P S` (closed shell) and
   `tr(P S) = 2`.
2. **Known answer**: the Mayer bond index of H₂ is `B_HH' = 1` (a single bond), each atom has
   `Σ_B B_AB = 2 = 2 Q_A`, and the total is `2 N = 4`.
3. **Orthonormal basis**: with `S = 1` the closed-shell bonding density matrix is `P = J`; its
   Wiberg index is `1` and equals the Mayer index.
-/

namespace Coelestis.Bonding.BondIndicesTest

open Matrix

/-- The all-ones 2×2 matrix `J`. -/
private def J : Matrix (Fin 2) (Fin 2) ℝ := fun _ _ => 1

/-- Overlap matrix of two normalized orbitals with overlap `1/2`. -/
private noncomputable def S : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = j then 1 else 1 / 2

/-- Closed-shell bonding-orbital density matrix of minimal-basis H₂ at `s = 1/2`. -/
private noncomputable def P : Matrix (Fin 2) (Fin 2) ℝ := (2 / 3 : ℝ) • J

private theorem PS_eq : P * S = J := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [P, S, J, Matrix.mul_apply, Fin.sum_univ_two]

private theorem JJ_eq : J * J = (2 : ℝ) • J := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [J, Matrix.mul_apply, Fin.sum_univ_two]

private theorem closedShell : (P * S) * (P * S) = (2 : ℝ) • (P * S) := by
  rw [PS_eq, JJ_eq]

private theorem trace_PS : (P * S).trace = (2 : ℕ) := by
  rw [PS_eq]; norm_num [J, trace, Fin.sum_univ_two]

/-- Test 1: the hypotheses of CB-13.2, CB-13.4 and CB-13.5 can hold together. -/
example : P.IsSymm ∧ (P * S) * (P * S) = (2 : ℝ) • (P * S) ∧ (P * S).trace = (2 : ℕ) :=
  ⟨by ext i j; simp [P, J], closedShell, trace_PS⟩

private theorem filter_id (a : Fin 2) : (Finset.univ.filter fun μ : Fin 2 => id μ = a) = {a} := by
  ext μ; simp

/-- Test 2a: the Mayer bond index of minimal-basis H₂ is `1`. -/
example : mayerIndex id P S 0 1 = 1 := by
  rw [mayerIndex, filter_id, filter_id, Finset.sum_singleton, Finset.sum_singleton, PS_eq]
  norm_num [J]

/-- Test 2b: each atom's Mayer indices sum to `2 = 2 Q_A`, and all of them sum to `2 N = 4`. -/
example (a : Fin 2) : ∑ b, mayerIndex id P S a b = 2 ∧ ∑ a, ∑ b, mayerIndex id P S a b = 4 := by
  refine ⟨?_, ?_⟩
  · rw [(mayer_valence id P S closedShell a).1, mullikenGross, filter_id, Finset.sum_singleton,
      mullikenOrbital, PS_eq]
    norm_num [J]
  · rw [mayerIndex_sum_eq_two_electronNumber id P S 2 closedShell trace_PS]
    norm_num

/-- Test 3: in an orthonormal basis the H₂ density matrix is `J`; Wiberg and Mayer indices are
both `1`. -/
example : wibergIndex id J 0 1 = 1 ∧ mayerIndex id J 1 0 1 = 1 := by
  have hW : wibergIndex id J 0 1 = 1 := by
    rw [wibergIndex, filter_id, filter_id, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [J]
  exact ⟨hW, (mayerIndex_one_eq_wibergIndex id J (by ext; rfl) 0 1).trans hW⟩

end Coelestis.Bonding.BondIndicesTest
