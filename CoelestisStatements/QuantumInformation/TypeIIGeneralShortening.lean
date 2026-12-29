import QecCert.Propagation

/-!
# QI-107 · Binary Type II shortening at arbitrary length and coordinate

Starting with a binary Type II stabilizer state of length n+1∶
purity follows from self-duality. Apply the imported coordinate puncturing
theorem and transfer parity via the zero deleted component. The punctured
code is pure, encodes one qubit, and retains even stabilizer weights.
The proof generalizes the imported length-24 coupling argument.

QI-63 extension (appended): composing this shortening with the nonexistence implications gives
Type II shortening at all binary parameters `n, d ≥ 2`: no (pure) Type II `[[n, 1, ≥ d−1]]₂` code
implies no Type II `[[n+1, 0, ≥ d]]₂` state, and the exact-distance form (no pure exact
`[[n, 1, d−1]]₂` Type II code implies no exact `[[n+1, 0, d]]₂` Type II state), generalizing the
imported `[[23,1,9]]₂ → [[24,0,10]]₂` case. No particular code is claimed to exist or not.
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

-- ==== appended: R-QI22-QI63-QA32 (Claude Opus 5.5 medium, 2026-12-25) ==== QI-63: QI-107 composed with QI-63.2–63.4

/-- Pure Type II shortening at general binary parameters (general form of QI-63.4):
no pure Type II `[[n, 1, ≥ d-1]]₂` code implies no Type II `[[n+1, 0, ≥ d]]₂` state. -/
theorem typeII_shortening_nonexistence_pure {n d : Nat} (hd : 2 ≤ d)
    (hNo : ¬ ∃ H' : Fin (1 * (n - 1)) → SympVec (Fp 2) n,
      IsPureStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧ IsTypeIIBinary H') :
    ¬ ∃ H : Fin (1 * (n + 1 - 0)) → SympVec (Fp 2) (n + 1),
      IsStabilizerCode (Fp 2) (Fp 2) (n + 1) 0 d H ∧ IsTypeIIBinary H := by
  sorry

/-- Type II shortening at general binary parameters (general form of QI-63.2):
no Type II `[[n, 1, ≥ d-1]]₂` code implies no Type II `[[n+1, 0, ≥ d]]₂` state. -/
theorem typeII_shortening_nonexistence {n d : Nat} (hd : 2 ≤ d)
    (hNo : ¬ ∃ H' : Fin (1 * (n - 1)) → SympVec (Fp 2) n,
      IsStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧ IsTypeIIBinary H') :
    ¬ ∃ H : Fin (1 * (n + 1 - 0)) → SympVec (Fp 2) (n + 1),
      IsStabilizerCode (Fp 2) (Fp 2) (n + 1) 0 d H ∧ IsTypeIIBinary H := by
  sorry

/-- Exact-distance Type II shortening at general binary parameters (general form of QI-63.3):
no pure Type II `[[n, 1, d-1]]₂` code of exact distance `d-1` implies no Type II
`[[n+1, 0, d]]₂` state of exact distance `d`. -/
theorem typeII_shortening_nonexistence_exact {n d : Nat} (hd : 2 ≤ d)
    (hNo : ¬ ∃ H' : Fin (1 * (n - 1)) → SympVec (Fp 2) n,
      IsExactStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧
      IsPureStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧ IsTypeIIBinary H') :
    ¬ ∃ H : Fin (1 * (n + 1 - 0)) → SympVec (Fp 2) (n + 1),
      IsExactStabilizerCode (Fp 2) (Fp 2) (n + 1) 0 d H ∧ IsTypeIIBinary H := by
  sorry


end Coelestis.QuantumInformation
