import CoelestisStatements.CondensedMatter.BetheManyMagnonBulk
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
  sorry

end Coelestis.CondensedMatter
