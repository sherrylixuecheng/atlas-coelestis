import Coelestis.QuantumInformation.QuantumSingletonBound

/-!
# QI-26 · Tests for the quantum Singleton bound

Known answers: matrix units; an operator supported on no qubit is a multiple of the identity;
no `[[4, 1, 3]]` qubit code exists (the bound gives `5 ≤ 4`), while the `[[5, 1, 3]]`
parameters saturate it.

Non-vacuity witness: a single codeword (`K = 1`) on zero qubits is orthonormal and detects every
operator, so all hypotheses of the dimension form `qsb_card_mul_le` hold together for `d = 1`,
and the bound `1 · 4^0 ≤ 2^0` is saturated.

Necessity of `k > 0`: the same single codeword has distance `5` in the Knill–Laflamme sense,
while `2(5 - 1) + 0 ≤ 0` fails, so the hypothesis `k > 0` of `qsb_quantum_singleton` cannot be
dropped for this definition of distance.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation Matrix

/-- Known answer: `|0⟩⟨1|` has entry `1` at `(0, 1)`. -/
example : qsbUnit (0 : Fin 2) 1 0 1 = 1 := by simp [qsbUnit]

/-- Known answer: `|0⟩⟨1|` has entry `0` at `(1, 0)`. -/
example : qsbUnit (0 : Fin 2) 1 1 0 = 0 := by simp [qsbUnit]

/-- Known answer: an operator supported on no qubit is `M(∅, ∅)` times the identity. -/
private theorem qsbLift_empty {n : ℕ}
    (M : Matrix ((∅ : Finset (Fin n)) → Fin 2) ((∅ : Finset (Fin n)) → Fin 2) ℂ)
    (i j : Fin n → Fin 2) :
    qsbLift ∅ M i j = if ∀ q, i q = j q then M (fun q => i q) (fun q => j q) else 0 := by
  simp [qsbLift]

/-- A single codeword on zero qubits. -/
private def qsbTestWord : Fin 1 → (Fin 0 → Fin 2) → ℂ := fun _ _ => 1

private theorem qsbTestWord_orthonormal : qsbOrthonormal qsbTestWord := by
  intro r r'
  obtain rfl : r = 0 := Subsingleton.elim _ _
  obtain rfl : r' = 0 := Subsingleton.elim _ _
  rw [if_pos rfl]
  simp [qsbTestWord, dotProduct]

/-- A single codeword satisfies the Knill–Laflamme condition for every operator. -/
private theorem qsb_detects_of_single {n : ℕ} (v : Fin 1 → (Fin n → Fin 2) → ℂ) (S : Finset (Fin n)) :
    qsbDetects v S := by
  intro M
  refine ⟨star (v 0) ⬝ᵥ (qsbLift S M *ᵥ v 0), fun r r' => ?_⟩
  obtain rfl : r = 0 := Subsingleton.elim _ _
  obtain rfl : r' = 0 := Subsingleton.elim _ _
  rw [if_pos rfl]

private theorem qsbTestWord_distance (d : ℕ) : qsbHasDistance qsbTestWord d := by
  unfold qsbHasDistance
  intro S _
  exact qsb_detects_of_single qsbTestWord S

/-- Non-vacuity: every hypothesis of the dimension form holds for the single codeword with
`d = 1`, and the bound is saturated. -/
example : 1 * 4 ^ (1 - 1) ≤ 2 ^ 0 :=
  qsb_card_mul_le qsbTestWord (by norm_num) qsbTestWord_orthonormal le_rfl
    (qsbTestWord_distance 1) (by norm_num)

/-- `k > 0` is needed: a single codeword has distance `5`, but `2(5 - 1) + 0 ≤ 0` is false. -/
example : qsbHasDistance qsbTestWord 5 ∧ ¬ (2 * (5 - 1) + 0 ≤ 0) :=
  ⟨qsbTestWord_distance 5, by norm_num⟩

/-- Known answer: there is no `[[4, 1, 3]]` qubit code. -/
example (v : Fin (2 ^ 1) → (Fin 4 → Fin 2) → ℂ) (hON : qsbOrthonormal v)
    (hdist : qsbHasDistance v 3) : False := by
  have := qsb_quantum_singleton v (by norm_num) hON (by norm_num) hdist
  omega

/-- Known answer: the `[[5, 1, 3]]` parameters saturate the bound, `2(3 - 1) + 1 = 5`. -/
example : 2 * (3 - 1) + 1 = 5 := by norm_num

end Coelestis.QuantumInformation.Test
