import DFT.Lattice.TDDFT.Frozen
import Mathlib

/-!
# Complete spectrum of the half-filled Hubbard dimer sector (CD-10)

Theory: the two-electron, zero-magnetization sector of the two-site Hubbard model in the
vendored up-first ordering.
Setting: real hopping and interaction, four-dimensional sector matrix `hubD`.
Proved: a real number is an eigenvalue exactly when it is `0`, `U`, or a root of
`x² - U x - 4 t²`; every eigenvector outside the first two eigenvalues is symmetric under the
exchange of the two sites and orthogonal to the triplet; at zero hopping the value `0` is
doubly degenerate, so the ground state is not unique.
Proof sketch: subtract the paired component equations.
Not covered: the other particle-number sectors (listed on paper), longer chains, dynamics.
Catalogue id: CD-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix DFT.Lattice.TDDFT

/-- Component form of the eigenvalue equation. -/
theorem hubD_eigen_iff (t U x : ℝ) (v : Fin 4 → ℝ) :
    hubD t U *ᵥ v = x • v ↔
      U * v 0 - t * (v 1 + v 2) = x * v 0 ∧ -t * (v 0 + v 3) = x * v 1 ∧
        -t * (v 0 + v 3) = x * v 2 ∧ U * v 3 - t * (v 1 + v 2) = x * v 3 := by
  sorry

/-- Away from the eigenvalues `0` and `U`, eigenvectors are symmetric in both pairs. -/
theorem hubD_eigenvector_symmetric {t U x : ℝ} {v : Fin 4 → ℝ} (hx : x ≠ 0) (hxU : x ≠ U)
    (hEigen : hubD t U *ᵥ v = x • v) : v 1 = v 2 ∧ v 0 = v 3 ∧ v ⬝ᵥ tripD = 0 := by
  sorry

/-- The complete list of eigenvalues of the sector. -/
theorem hubD_eigenvalue_iff (t U x : ℝ) :
    (∃ v : Fin 4 → ℝ, v ≠ 0 ∧ hubD t U *ᵥ v = x • v) ↔
      x = 0 ∨ x = U ∨ x ^ 2 - U * x - 4 * t ^ 2 = 0 := by
  sorry

/-- Without hopping the sector has two independent zero-energy vectors: uniqueness of the
repulsive ground state needs `t ≠ 0`. -/
theorem hubD_zero_hopping_degenerate (U : ℝ) :
    hubD 0 U *ᵥ ![0, 1, 0, 0] = (0 : ℝ) • ![0, 1, 0, 0] ∧
      hubD 0 U *ᵥ ![0, 0, 1, 0] = (0 : ℝ) • ![0, 0, 1, 0] := by
  sorry

end Coelestis.CondensedMatter
