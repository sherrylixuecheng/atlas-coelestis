import Coelestis.QuantumInformation.OddPauliMubObstruction

namespace CoelestisTest.QuantumInformation

open WeylMagic

example : 3 ≤ (3 : Nat) := by decide
example : (3 : Nat) % 2 = 1 := by decide

example (s : Nat → Nat → Int) :
    ¬ IsScaledPauliMUBSpectrum 3 s := by
  exact Coelestis.QuantumInformation.no_odd_pauli_mub_all_n 3 (by decide) (by decide) s

end CoelestisTest.QuantumInformation
