import Mathlib

/-!
# CP-05 · Finite-width Kaufman dispersion bridge

Proof of the finite mode-product identity.  It is deliberately independent of
the construction of the Kaufman diagonalizer, which is supplied by the parent
spectral assembly.
-/

set_option autoImplicit false
open scoped BigOperators
namespace Coelestis.CriticalPhenomena

theorem ising_finite_width_dispersion_sector_identity
    {ι κ : Type*} [Fintype κ]
    (eigen : ι → ℝ) (sectorSign : ι → ℝ) (gamma : κ → ℝ)
    (hsector : ∀ a, sectorSign a ^ 2 = 1)
    (hdisp : ∀ a, eigen a = sectorSign a * Real.exp (∑ k, gamma k)) :
    ∀ a, eigen a ^ 2 = Real.exp (2 * ∑ k, gamma k) := by
  intro a
  calc
    eigen a ^ 2 = (sectorSign a * Real.exp (∑ k, gamma k)) ^ 2 := by rw [hdisp a]
    _ = sectorSign a ^ 2 * (Real.exp (∑ k, gamma k)) ^ 2 := by rw [mul_pow]
    _ = (Real.exp (∑ k, gamma k)) ^ 2 := by rw [hsector a]; simp
    _ = Real.exp (∑ k, gamma k) * Real.exp (∑ k, gamma k) := by rw [pow_two]
    _ = Real.exp ((∑ k, gamma k) + (∑ k, gamma k)) := by rw [← Real.exp_add]
    _ = Real.exp (2 * ∑ k, gamma k) := by congr 1; ring

theorem ising_transfer_dispersion_sector_identity
    (w : ℕ) (eigen sectorSign : (Fin (w + 1) → Bool) → ℝ)
    (gamma : Fin (w + 1) → ℝ)
    (hsector : ∀ a, sectorSign a ^ 2 = 1)
    (hdisp : ∀ a, eigen a = sectorSign a * Real.exp (∑ k, gamma k)) :
    ∀ a, eigen a ^ 2 = Real.exp (2 * ∑ k, gamma k) := by
  exact ising_finite_width_dispersion_sector_identity eigen sectorSign gamma hsector hdisp

end Coelestis.CriticalPhenomena
