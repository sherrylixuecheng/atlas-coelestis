import QecCert.Propagation

/-!
# QI-63 · Shortening preserves divisibility of stabilizer weights

For additive stabilizer codes over any trace pair of finite fields supported by the library, start
with a pure code whose stabilizer weights are all divisible by `m`. Shortening at any coordinate
gives a pure code with one more logical qudit, distance lower by one, and stabilizer weights
divisible by `m`. The new stabilizers are old stabilizers vanishing at the coordinate, so deleting
it does not change the weight. The binary case `m = 2`, `k = 0` is QI-107; there purity follows
from self-duality, while for `k > 0` it is a hypothesis.

Proof by GPT-6.2 Sol medium.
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
  obtain ⟨_, H', hNewPure, hNewStab⟩ := pure_puncturing_at hd p H hPure
  refine ⟨H', hNewPure, ?_⟩
  intro u' hu'
  obtain ⟨u, hu, hProj, rfl⟩ := (hNewStab u').mp hu'
  have hWeight : sympWeight u = sympWeight (punctureAt p u) := by
    calc
      sympWeight u = sympWeight (punctureAt p u) + sympWeight (projAt p u) := by
        rw [← sympWeight_spliceAt, spliceAt_puncture_proj]
      _ = sympWeight (punctureAt p u) := by rw [(sympWeight_eq_zero_iff _).mpr hProj, Nat.add_zero]
  rw [← hWeight]
  exact hDvd u hu

end Coelestis.QuantumInformation
