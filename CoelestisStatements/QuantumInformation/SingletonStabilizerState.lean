import CertBounds.Singleton

/-!
# QI-108 · Singleton bound for the pure distance of stabilizer states

For zero logical qudits the imported degenerate logical distance is vacuous.
Use instead the minimum weight of nonzero stabilizer vectors. If that pure
distance is at least d, the stabilizer intersects the local Pauli subspace
on any d−1 sites trivially. The rank of the direct sum fits inside the full
Pauli space and gives 2(d−1)≤n.
-/

namespace Coelestis.QuantumInformation

open CertBounds CertBounds.Spec Module

/-- The quantum Singleton ceiling for a pure additive stabilizer state. -/
theorem singleton_stabilizer_state {p m n d : ℕ} [Fact p.Prime] (hm : 0 < m) (hn : 0 < n)
    (C : AdditiveStabilizerCode p m n 0)
    (hpure : ∀ v ∈ C.S, v ≠ 0 → d ≤ wt v) :
    2 * (d - 1) ≤ n := by
  sorry

end Coelestis.QuantumInformation
