import Coelestis.CondensedMatter.BetheManyMagnonBulk
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# CD-04 · Periodic winding of the many-magnon coordinate Bethe wave

Moving the first ordered coordinate through a ring of length (L) rotates
the slots and adds (L) to the coordinate that becomes the last one. The
multiplicative Bethe winding equations compensate the corresponding
phase in each term of the permutation sum. Bulk and contact equations
are handled separately. Existence of scattering amplitudes for all
solutions of the rapidity equations and completeness remain open.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Lift the change of ordered chart at the seam to integer coordinates. -/
def betheWoundCoordinates {m : ℕ} (L : ℕ) (x : Fin (m + 1) → ℤ) : Fin (m + 1) → ℤ :=
  Function.update (x ∘ finRotate (m + 1)) (Fin.last m) (x 0 + L)

/-- For any number of magnons, the multiplicative Bethe equations imply ring winding. -/
theorem bethe_many_magnon_winding {m : ℕ} (L : ℕ) (z : Fin (m + 1) → ℂ)
    (hz : ∀ i, z i ≠ 0) (c : Equiv.Perm (Fin (m + 1)) → ℂ)
    (hBethe : ∀ σ, c σ = c ((finRotate (m + 1)).trans σ) * z (σ 0) ^ L)
    (x : Fin (m + 1) → ℤ) :
    betheBulkWave z c x = betheBulkWave z c (betheWoundCoordinates L x) := by
  let ρ := finRotate (m + 1)
  let τ : Equiv.Perm (Equiv.Perm (Fin (m + 1))) :=
    { toFun := fun σ => ρ.trans σ
      invFun := fun σ => ρ.symm.trans σ
      left_inv := by intro σ; ext i; simp
      right_inv := by intro σ; ext i; simp }
  have hrot : ρ (Fin.last m) = 0 := finRotate_last
  have hmono (σ : Equiv.Perm (Fin (m + 1))) :
      betheBulkMonomial z (τ σ) (x ∘ ρ) = betheBulkMonomial z σ x := by
    unfold betheBulkMonomial
    exact Equiv.prod_comp ρ (fun i => z (σ i) ^ x i)
  have hshift (σ : Equiv.Perm (Fin (m + 1))) :
      betheBulkMonomial z (τ σ) (betheWoundCoordinates L x) =
        betheBulkMonomial z σ x * z (σ 0) ^ L := by
    change betheBulkMonomial z (τ σ)
      (Function.update (x ∘ ρ) (Fin.last m) (x 0 + ↑L)) = _
    rw [show x 0 = (x ∘ ρ) (Fin.last m) by simp [Function.comp_apply, hrot],
      bethe_bulk_monomial_shift z hz, hmono, zpow_natCast]
    simp [τ, hrot] <;> rfl
  unfold betheBulkWave
  calc
    _ = ∑ σ, c (τ σ) * betheBulkMonomial z (τ σ) (betheWoundCoordinates L x) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [hshift, hBethe σ]
      change c (τ σ) * z (σ 0) ^ L * betheBulkMonomial z σ x = _
      ring
    _ = _ := Equiv.sum_comp τ (fun σ => c σ * betheBulkMonomial z σ (betheWoundCoordinates L x))

end Coelestis.CondensedMatter
