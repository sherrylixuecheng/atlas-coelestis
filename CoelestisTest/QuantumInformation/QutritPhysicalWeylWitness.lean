import Coelestis.QuantumInformation.QutritPhysicalWeylWitness

open Coelestis.QuantumInformation

example : (∑ i : Fin 3, Complex.normSq (qutritComplexWitness i)) = 50 :=
  qutrit_complex_weyl_witness.1

example : Complex.normSq (qutritWeylOverlap 1 0 / 50) = 1 / 4 :=
  qutrit_complex_weyl_witness.2 1 0 (Or.inl (by decide))
