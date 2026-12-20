import Mathlib
set_option autoImplicit false
namespace Coelestis.CondensedMatter
noncomputable def betheBulkMonomial {m : ℕ} (z : Fin m → ℂ)
    (σ : Equiv.Perm (Fin m)) (x : Fin m → ℤ) : ℂ :=
  ∏ i, (z (σ i)) ^ (x i)
noncomputable def betheBulkWave {m : ℕ} (z : Fin m → ℂ)
    (c : Equiv.Perm (Fin m) → ℂ) (x : Fin m → ℤ) : ℂ :=
  ∑ σ, c σ * betheBulkMonomial z σ x
theorem bethe_many_magnon_bulk_eigenvalue {m : ℕ} (z : Fin m → ℂ)
    (hz : ∀ i, z i ≠ 0) (c : Equiv.Perm (Fin m) → ℂ) (x : Fin m → ℤ) :
    (∑ j : Fin m, (betheBulkWave z c (Function.update x j (x j + 1)) +
      betheBulkWave z c (Function.update x j (x j + -1)) - 2 * betheBulkWave z c x)) =
      (∑ j : Fin m, (z j + (z j)⁻¹ - 2)) * betheBulkWave z c x := by sorry
end Coelestis.CondensedMatter
