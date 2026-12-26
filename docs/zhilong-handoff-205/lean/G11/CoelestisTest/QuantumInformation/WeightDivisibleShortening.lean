import Coelestis.QuantumInformation.WeightDivisibleShortening

/-!
The binary doubly even hypothesis `m = 4` is an instance of the statement.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation
open QecCert

/-- Doubly even specialization at the first coordinate. -/
example {n d : Nat} (hd : 2 ≤ d)
    (H : Fin (TraceField.deg (Fp 2) (Fp 2) * (n + 1 - 0)) → SympVec (Fp 2) (n + 1))
    (hPure : IsPureStabilizerCode (Fp 2) (Fp 2) (n + 1) 0 d H)
    (hDvd : ∀ u, stabSubspace (Fp 2) H u → 4 ∣ sympWeight u) :
    ∃ H', IsPureStabilizerCode (Fp 2) (Fp 2) n 1 (d - 1) H' ∧
      ∀ u', stabSubspace (Fp 2) H' u' → 4 ∣ sympWeight u' :=
  pure_shortening_weight_dvd 4 hd 0 H hPure hDvd

end Coelestis.QuantumInformation.Test
