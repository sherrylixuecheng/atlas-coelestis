import QecCert.Propagation

/-!
# QI-107 · Binary Type II shortening at arbitrary length and coordinate

Starting with a binary Type II stabilizer state of length n+1∶
purity follows from self-duality. Apply the imported coordinate puncturing
theorem and transfer parity via the zero deleted component. The punctured
code is pure, encodes one qubit, and retains even stabilizer weights.
The proof generalizes the imported length-24 coupling argument.
-/

namespace Coelestis.QuantumInformation

open QecCert

/-- Arbitrary-coordinate Type II shortening takes a self-dual binary state to a pure one-qubit code. -/
theorem typeII_shortening_at {n d : Nat} (hd : 2 ≤ d) (p : Fin (n + 1))
    (H : Fin (1 * (n + 1 - 0)) → SympVec (Fp 2) (n + 1))
    (hcode : IsStabilizerCode (Fp 2) (Fp 2) (n + 1) 0 d H) (hType : IsTypeIIBinary H) :
    ∃ H' : Fin (1 * (n - 1)) → SympVec (Fp 2) n,
      IsPureStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧ IsTypeIIBinary H' := by
  sorry

end Coelestis.QuantumInformation
