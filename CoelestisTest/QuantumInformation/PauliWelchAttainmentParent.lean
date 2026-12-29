import Coelestis.QuantumInformation.PauliWelchAttainmentParent

/-! Check the distinguished Hoggar amplitude and a nonidentity overlap.
The two-qubit Welch equality cannot hold in this tensor-Pauli model. -/

set_option autoImplicit false

open AsymptoticMagic Coelestis.QuantumInformation

example : hoggarTensorPauliState 0 = ((Real.sqrt 12 : ℂ)⁻¹ : ℂ) * (-1 + 2 * Complex.I) := by
  simp [hoggarTensorPauliState, Pi.smul_apply, smul_eq_mul] <;> ring

example :
    Complex.normSq (innerProd hoggarTensorPauliState
      (pauliApply (eVec (0 : Fin 3), 0) hoggarTensorPauliState)) = 1 / 9 := by
  apply pauli_hoggar_witness.2
  intro h
  have hFirst : eVec (0 : Fin 3) = 0 := congrArg Prod.fst h
  have hValue := congrFun hFirst (0 : Fin 3)
  simp [eVec, Pi.single_apply] at hValue

example : ¬ ∃ ψ : QState 2, IsUnitState ψ ∧ pauliMoment4 2 ψ = 8 / 5 := by
  intro h
  have hCases := (tensor_pauli_welch_attainable_iff (n := 2) (by decide)).mp
    (by norm_num at h ⊢; exact h)
  omega
