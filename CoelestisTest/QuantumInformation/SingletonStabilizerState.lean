import Coelestis.QuantumInformation.SingletonStabilizerState

open Coelestis.QuantumInformation

open CertBounds.Spec

example (C : AdditiveStabilizerCode 2 1 1 0)
    (hpure : ∀ v ∈ C.S, v ≠ 0 → 1 ≤ wt v) : 2 * (1 - 1) ≤ 1 := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  exact singleton_stabilizer_state (by norm_num) (by norm_num) C hpure
