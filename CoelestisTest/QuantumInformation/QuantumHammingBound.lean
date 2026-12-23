import Coelestis.QuantumInformation.QuantumHammingBound

/-!
# QI-27 · Tests for the quantum Hamming bound

Non-vacuity witness: for `t = 0` the only Pauli string of weight `0` is the identity, so the
nondegeneracy hypothesis holds for every code, in particular for the full space `C = ⊤`, which
saturates the bound (`1 · 2^n = 2^n`). For `t = 1` the zero code satisfies the hypothesis
trivially. Known answers: `|E_1| = 1 + 3n` for `n = 5` is `16`, and the `[[5, 1, 3]]` parameters
(`n = 5`, `k = 1`, `t = 1`) saturate the bound, `2 · 16 = 32 = 2^5`; `|E_2| = 1 + 15 + 90 = 106`
for `n = 5`; the weight of `X ⊗ I ⊗ Z` is `2`; the Pauli matrices satisfy `X Z = -i Y`.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation Module Finset

/-- Known answer: `|E_1| = 16` on five qubits. -/
example : (hammingPauliBall 5 1).card = 16 := by
  rw [hammingPauliBall_card]; decide

/-- Known answer: `|E_2| = 106` on five qubits. -/
example : (hammingPauliBall 5 2).card = 106 := by
  rw [hammingPauliBall_card]; decide

/-- The `[[5, 1, 3]]` parameters saturate the bound: `2^1 · (1 + 15) = 2^5`. -/
example : 2 ^ 1 * ∑ j ∈ range (1 + 1), Nat.choose 5 j * 3 ^ j = 2 ^ 5 := by decide

/-- Known answer: `X ⊗ I ⊗ Z` has weight `2`. -/
example : hammingPauliWeight (![1, 0, 3] : Fin 3 → Fin 4) = 2 := by decide

/-- Known answer: `X Z = -i Y`. -/
example : hammingPauli 1 * hammingPauli 3 = -Complex.I • hammingPauli 2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hammingPauli, Matrix.mul_apply, Fin.sum_univ_two]

/-- For `t = 0` the error set is the identity alone. -/
private theorem hammingPauliBall_zero (n : ℕ) : hammingPauliBall n 0 = {0} := by
  ext p
  simp only [hammingPauliBall, hammingPauliWeight, mem_filter, mem_univ, true_and,
    nonpos_iff_eq_zero, card_eq_zero, filter_eq_empty_iff, not_not, mem_singleton, funext_iff,
    Pi.zero_apply, forall_const]

/-- Non-vacuity witness: for `t = 0` the full space satisfies the nondegeneracy hypothesis. -/
private theorem hamming_witness_top (n : ℕ) :
    ∀ p ∈ hammingPauliBall n 0, ∀ q ∈ hammingPauliBall n 0, p ≠ q →
      ∀ x ∈ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2))), ∀ y ∈ (⊤ : Submodule ℂ _),
        inner ℂ (hammingPauliOp p x) (hammingPauliOp q y) = 0 := by
  intro p hp q hq hpq
  rw [hammingPauliBall_zero, mem_singleton] at hp hq
  exact absurd (hp.trans hq.symm) hpq

/-- The witness saturates the bound: `dim ⊤ = 2^n` and the conclusion holds with equality. -/
example (n : ℕ) :
    (∑ j ∈ range (0 + 1), n.choose j * 3 ^ j) *
        finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2))) = 2 ^ n := by
  simp [finrank_euclideanSpace]

example (n : ℕ) :
    (∑ j ∈ range (0 + 1), n.choose j * 3 ^ j) *
        finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2))) ≤ 2 ^ n :=
  quantumHamming_bound ⊤ (hamming_witness_top n)

/-- For `t = 1` the zero code satisfies the nondegeneracy hypothesis. -/
private theorem hamming_witness_bot (n : ℕ) :
    ∀ p ∈ hammingPauliBall n 1, ∀ q ∈ hammingPauliBall n 1, p ≠ q →
      ∀ x ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin n → Fin 2))), ∀ y ∈ (⊥ : Submodule ℂ _),
        inner ℂ (hammingPauliOp p x) (hammingPauliOp q y) = 0 := by
  intro p _ q _ _ x hx y _
  rw [Submodule.mem_bot] at hx
  simp [hx]

end Coelestis.QuantumInformation.Test
