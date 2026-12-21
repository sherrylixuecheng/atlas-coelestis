import WeylMagic.TwoAdicObstruction

/-!
# QI-42 · Odd-qubit obstruction for the squared Pauli-spectrum encoding

For every odd `n ≥ 3`, no integer-valued signed Pauli table satisfies the
scaled Pauli MUB spectrum conditions and the squared idempotence equations.
This statement concerns the finite integer encoding only.
-/
namespace Coelestis.QuantumInformation

open WeylMagic

theorem no_odd_pauli_mub_all_n (n : Nat) (hn3 : 3 ≤ n) (hodd : n % 2 = 1)
    (s : Nat → Nat → Int) : ¬ IsScaledPauliMUBSpectrum n s := by
  sorry

end Coelestis.QuantumInformation
