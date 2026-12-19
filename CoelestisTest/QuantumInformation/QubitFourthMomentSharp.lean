import Coelestis.QuantumInformation.QubitFourthMomentSharp

open Coelestis.QuantumInformation

example : qubitPauliFourthMoment 1 0 0 = 2 := by norm_num [qubitPauliFourthMoment]

example : 4 / 3 ≤ qubitPauliFourthMoment 1 0 0 :=
  qubit_pauli_fourth_moment_lower (by norm_num)
