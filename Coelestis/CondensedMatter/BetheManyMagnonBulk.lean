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
  unfold betheBulkMonomial
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul Finset.univ (fun i => z (σ i) ^ x i) (Finset.mem_univ j)]
  have h : (∏ i ∈ Finset.univ.erase j, z (σ i) ^ Function.update x j (x j + d) i) =
      ∏ i ∈ Finset.univ.erase j, z (σ i) ^ x i := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h, Function.update_self, zpow_add₀ (hz (σ j)), mul_assoc]

theorem bethe_many_magnon_bulk {m : ℕ} (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0)
    (c : Equiv.Perm (Fin m) → ℂ) (x : Fin m → ℤ) :
    (∑ j : Fin m, (betheBulkWave z c (Function.update x j (x j + 1)) +
       betheBulkWave z c (Function.update x j (x j + -1)) - 2 * betheBulkWave z c x)) =
    (∑ j : Fin m, (z j + (z j)⁻¹ - 2)) * betheBulkWave z c x := by
  simp only [betheBulkWave, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have h (j : Fin m) :
      c σ * betheBulkMonomial z σ (Function.update x j (x j + 1)) +
        c σ * betheBulkMonomial z σ (Function.update x j (x j + -1)) -
        2 * (c σ * betheBulkMonomial z σ x) =
      (z (σ j) + (z (σ j))⁻¹ - 2) * (c σ * betheBulkMonomial z σ x) := by
    rw [bethe_bulk_monomial_shift z hz, bethe_bulk_monomial_shift z hz]
    simp only [zpow_one, zpow_neg]
    ring
  simp_rw [h, ← Finset.sum_mul]
  rw [Equiv.sum_comp σ (fun j => z j + (z j)⁻¹ - 2)]

/-- The coordinate Bethe wave is a bulk eigenfunction with the additive
dispersion obtained by summing the one-magnon symbols. -/
theorem bethe_many_magnon_bulk_eigenvalue {m : ℕ} (z : Fin m → ℂ)
    (hz : ∀ i, z i ≠ 0) (c : Equiv.Perm (Fin m) → ℂ)
    (x : Fin m → ℤ) :
    (∑ j : Fin m, (betheBulkWave z c (Function.update x j (x j + 1)) +
      betheBulkWave z c (Function.update x j (x j + -1)) -
      2 * betheBulkWave z c x)) =
      (∑ j : Fin m, (z j + (z j)⁻¹ - 2)) * betheBulkWave z c x := by
  exact bethe_many_magnon_bulk z hz c x

theorem bethe_bulk_monomial_shift_zero {m : ℕ} (z : Fin m → ℂ)
    (hz : ∀ i, z i ≠ 0) (σ : Equiv.Perm (Fin m)) (x : Fin m → ℤ) (j : Fin m) :
    betheBulkMonomial z σ (Function.update x j (x j : ℤ)) = betheBulkMonomial z σ x := by
  simpa using bethe_bulk_monomial_shift z hz σ x j 0

end Coelestis.CondensedMatter
