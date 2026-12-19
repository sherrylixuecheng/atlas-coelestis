import Mathlib

/-!
# CP-20 · The four-replica identity for the third cumulant

For arbitrary finite-state weights with positive partition sum, the product
of three signed replica coordinates has expectation minus four times the
third joint cumulant. Grouping the replicas into two independent pairs
makes the alternating terms cancel. This is the algebraic identity, before
using ferromagnetic coupling and local spin moment positivity.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

/-- The unnormalized product of signed coordinates is minus four partition sums
times the normalized joint third cumulant. -/
theorem ghs_four_replica_identity {Ω : Type*} [Fintype Ω] (w x y z : Ω → ℝ)
    (hZ : 0 < ∑ s, w s) :
    let Z := ∑ s, w s
    let m := fun f : Ω → ℝ => (∑ s, f s * w s) / Z
    (∑ q : Ω × Ω × Ω × Ω,
      (x q.1 + x q.2.1 - x q.2.2.1 - x q.2.2.2) *
        (y q.1 - y q.2.1 + y q.2.2.1 - y q.2.2.2) *
        (-z q.1 + z q.2.1 + z q.2.2.1 - z q.2.2.2) *
        (w q.1 * w q.2.1 * w q.2.2.1 * w q.2.2.2)) =
      -4 * Z ^ 4 * (m (fun s => x s * y s * z s) -
        m (fun s => x s * y s) * m z - m (fun s => x s * z s) * m y -
        m (fun s => y s * z s) * m x + 2 * m x * m y * m z) := by
  sorry

end Coelestis.CriticalPhenomena
