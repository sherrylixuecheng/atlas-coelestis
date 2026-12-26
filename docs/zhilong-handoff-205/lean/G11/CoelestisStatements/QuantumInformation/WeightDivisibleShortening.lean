import QecCert.Propagation

/-!
# QI-63 · Shortening preserves divisibility of stabilizer weights

For additive stabilizer codes over any trace pair of finite fields supported by the library, start
with a pure code whose stabilizer weights are all divisible by `m`. Shortening at any coordinate
gives a pure code with one more logical qudit, distance lower by one, and stabilizer weights
divisible by `m`. The new stabilizers are old stabilizers vanishing at the coordinate, so deleting
it does not change the weight. The binary case `m = 2`, `k = 0` is QI-107; there purity follows
from self-duality, while for `k > 0` it is a hypothesis.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

open QecCert

/-- Shortening a pure code with `m`-divisible stabilizer weights at any coordinate. -/
theorem pure_shortening_weight_dvd {K F : Type} [QField K] [QField F] [tf : TraceField K F]
    {n k d : Nat} (m : Nat) (hd : 2 ≤ d) (p : Fin (n + 1))
    (H : Fin (tf.deg * (n + 1 - k)) → SympVec F (n + 1))
    (hPure : IsPureStabilizerCode K F (n + 1) k d H)
    (hDvd : ∀ u, stabSubspace K H u → m ∣ sympWeight u) :
    ∃ H' : Fin (tf.deg * (n - (k + 1))) → SympVec F n,
      IsPureStabilizerCode K F n (k + 1) (d - 1) H' ∧
        ∀ u', stabSubspace K H' u' → m ∣ sympWeight u' := by
  sorry

end Coelestis.QuantumInformation
