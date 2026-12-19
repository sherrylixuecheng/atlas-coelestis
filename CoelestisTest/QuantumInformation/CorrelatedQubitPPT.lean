import Coelestis.QuantumInformation.CorrelatedQubitPPT

open Coelestis.QuantumInformation

open QIT Matrix
open scoped ComplexOrder MatrixOrder NNReal

example : (qubitBasisDensity false).matrix false false = 1 := by
  simp [qubitBasisDensity]

example : QIT.IsSeparable.{0, 0, 0} ((qubitBasisDensity false).prod (qubitBasisDensity false)) := by
  apply correlated_qubit_ppt_isSeparable
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp_all [State.prod, qubitBasisDensity, Matrix.kronecker, Matrix.kroneckerMap,
        Matrix.diagonal]
  · exact isPPT_prod _ _
