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
  have hpure := selfDual_stabilizerCode_isPure hcode
  obtain ⟨_, H', hPure', hSub⟩ := pure_puncturing_at (K := Fp 2) (F := Fp 2) hd p H hpure
  refine ⟨H', hPure', ?_⟩
  intro u' hu'
  obtain ⟨u, hu, hproj, rfl⟩ := (hSub u').mp hu'
  have hEven := hType u hu
  have hWeight : sympWeight u = sympWeight (punctureAt p u) := by
    conv => lhs; rw [← spliceAt_puncture_proj p u]
    rw [sympWeight_spliceAt, hproj, (sympWeight_eq_zero_iff (0 : SympVec (Fp 2) 1)).mpr rfl, Nat.add_zero]
  simpa only [hWeight] using hEven

end Coelestis.QuantumInformation
