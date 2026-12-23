import Coelestis.QuantumInformation.NoCommunicationKraus

/-!
# Tests for the Kraus-form no-communication theorem (QI-81 extension)

* Known answer: the partial trace over a qubit of the two-qubit identity has diagonal entry `2`.
* Non-vacuity: the completely dephasing qubit channel, with Kraus operators the two
  computational-basis projectors, satisfies the completeness hypothesis `hTP`, so the headline
  theorem applies to it for every two-qubit matrix. The trivial one-operator family `K = 1`
  is a second witness.
-/

set_option autoImplicit false

open QIT Matrix Coelestis.QuantumInformation
open scoped Kronecker

/-- Known answer: `(Tr_B 1)_{11} = dim B = 2` for two qubits. -/
example : partialTraceB (1 : CMatrix (Bool × Bool)) true true = 2 := by
  simp [partialTraceB, Fintype.sum_bool] <;> norm_num

/-- Kraus operators of the completely dephasing qubit channel: the projectors `|j⟩⟨j|`. -/
private noncomputable def dephasingKraus (j : Bool) : CMatrix Bool :=
  Matrix.diagonal fun k => if k = j then 1 else 0

/-- The dephasing projectors satisfy the completeness relation `Σ_j K_j† K_j = 1`. -/
private theorem dephasingKraus_complete : ∑ j, star (dephasingKraus j) * dephasingKraus j = 1 := by
  ext k l
  cases k <;> cases l <;>
    simp [dephasingKraus, Fintype.sum_bool, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.one_apply]

/-- Non-vacuity: dephasing Bob's qubit leaves Alice's reduced matrix unchanged. -/
example (X : CMatrix (Bool × Bool)) :
    partialTraceB (∑ j, ((1 : CMatrix Bool) ⊗ₖ dephasingKraus j) * X *
      star ((1 : CMatrix Bool) ⊗ₖ dephasingKraus j)) = partialTraceB X :=
  partialTraceB_kraus_eq X dephasingKraus dephasingKraus_complete

/-- Second witness: the single Kraus operator `1` satisfies the completeness relation. -/
example : ∑ _j : Unit, star (1 : CMatrix Bool) * (1 : CMatrix Bool) = 1 := by
  simp
