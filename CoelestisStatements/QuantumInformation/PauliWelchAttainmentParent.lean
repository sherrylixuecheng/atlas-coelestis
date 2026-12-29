import AsymptoticMagic.GeneralLowerBound

/-!
# Tensor-Pauli Welch equality for positive qubit count · QI-58

For a normalized pure state in the imported tensor-Pauli model the Welch
value is attained in exactly the one- and three-qubit cases. The familiar
Hoggar vector supplies the latter witness. Character orthogonality computes
its overlaps and the Welch excess identity turns their flatness into equality.
The existing gap for all other positive qubit counts remains quantitative.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open AsymptoticMagic
open scoped BigOperators

/-- The Hoggar vector with its distinguished component at the zero string. -/
noncomputable def hoggarTensorPauliState : QState 3 :=
  ((Real.sqrt 12 : ℂ)⁻¹ : ℂ) • (fun x => 1 + if x = 0 then -2 + 2 * Complex.I else 0)

/-- The normalized explicit three-qubit state has flat squared Pauli overlaps. -/
theorem pauli_hoggar_witness :
    IsUnitState hoggarTensorPauliState ∧
      ∀ p : PauliIdx 3, p ≠ 0 →
        Complex.normSq (innerProd hoggarTensorPauliState (pauliApply p hoggarTensorPauliState)) =
          1 / 9 := by
  sorry

/-- Among positive numbers of qubits, the tensor-Pauli Welch value is attained
exactly for one or three qubits. -/
theorem tensor_pauli_welch_attainable_iff {n : ℕ} (hn : 0 < n) :
    (∃ ψ : QState n, IsUnitState ψ ∧
      pauliMoment4 n ψ = 2 * (2 : ℝ) ^ n / ((2 : ℝ) ^ n + 1)) ↔ n = 1 ∨ n = 3 := by
  sorry

end Coelestis.QuantumInformation
