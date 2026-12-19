import CoelestisStatements.CondensedMatter.BetheManyMagnonBulk

/-!
# CD-04 · Pairwise contact condition in the many-magnon ansatz

For adjacent magnons at positions x and x+1, the omitted two
colliding hops must contribute twice the amplitude at the actual
configuration. In the permutation sum the terms cancel in pairs
under the swap of the assigned momenta. The amplitude relation is
explicit. Winding and eigenstate completeness remain separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

theorem bethe_many_magnon_contact {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (c : Equiv.Perm (Fin m) → ℂ) (x : Fin m → ℤ) (i j : Fin m) (hij : i ≠ j)
    (hx : x i = x j)
    (hscatter : ∀ σ : Equiv.Perm (Fin m),
      c σ * (1 + z (σ i) * z (σ j) - 2 * z (σ j)) +
      c ((Equiv.swap i j).trans σ) * (1 + z (σ i) * z (σ j) - 2 * z (σ i)) = 0) :
    betheBulkWave z c x +
      betheBulkWave z c
        (Function.update (Function.update x j (x j + 1)) i (x i + 1)) =
      2 * betheBulkWave z c (Function.update x j (x j + 1)) := by
  sorry

end Coelestis.CondensedMatter
