import Mathlib

/-!
# CD-04 · Bulk coordinate Bethe equation for arbitrarily many magnons

At a configuration with gaps between occupied sites, each coordinate
moves independently. For nonzero complex rapidities the permutation
sum of plane waves solves the free bulk difference equation, with one
dispersion contribution per rapidity. The contact and winding
conditions for more than two magnons require scattering relations.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

noncomputable def betheBulkMonomial {m : ℕ} (z : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℤ) : ℂ :=
  ∏ i, (z (σ i)) ^ (x i)

noncomputable def betheBulkWave {m : ℕ} (z : Fin m → ℂ)
    (c : Equiv.Perm (Fin m) → ℂ) (x : Fin m → ℤ) : ℂ :=
  ∑ σ, c σ * betheBulkMonomial z σ x

theorem bethe_bulk_monomial_shift {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℤ) (j : Fin m) (d : ℤ) :
    betheBulkMonomial z σ (Function.update x j (x j + d)) =
      betheBulkMonomial z σ x * (z (σ j)) ^ d := by
  sorry
theorem bethe_many_magnon_bulk {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (c : Equiv.Perm (Fin m) → ℂ) (x : Fin m → ℤ) :
    (∑ j : Fin m, (betheBulkWave z c (Function.update x j (x j + 1)) +
       betheBulkWave z c (Function.update x j (x j + -1)) - 2 * betheBulkWave z c x)) =
    (∑ j : Fin m, (z j + (z j)⁻¹ - 2)) * betheBulkWave z c x := by
  sorry
end Coelestis.CondensedMatter
