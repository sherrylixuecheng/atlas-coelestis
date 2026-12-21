import WeylMagic.TwoAdicObstruction

/-!
# QI-42 · Odd-qubit obstruction for the squared Pauli-spectrum encoding
-/
namespace Coelestis.QuantumInformation

open WeylMagic

theorem no_odd_pauli_mub_all_n (n : Nat) (hn3 : 3 ≤ n) (hodd : n % 2 = 1)
    (s : Nat → Nat → Int) : ¬ IsScaledPauliMUBSpectrum n s := by
  exact WeylMagic.no_odd_pauli_mub_all_n n hn3 hodd s

end Coelestis.QuantumInformation
