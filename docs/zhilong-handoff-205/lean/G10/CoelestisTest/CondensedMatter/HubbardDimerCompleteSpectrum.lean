import Coelestis.CondensedMatter.HubbardDimerCompleteSpectrum

/-!
# Tests for the Hubbard dimer spectrum (CD-10)

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter.Test

open Matrix DFT.Lattice.TDDFT

/-- Known answer: `t = 1`, `U = 3` has ground energy `-1`. -/
example : ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ hubD 1 3 *ᵥ v = (-1 : ℝ) • v :=
  (hubD_eigenvalue_iff 1 3 (-1)).mpr (Or.inr (Or.inr (by norm_num)))

/-- The value `1` is not an eigenvalue at `t = 1`, `U = 3`. -/
example : ¬ ∃ v : Fin 4 → ℝ, v ≠ 0 ∧ hubD 1 3 *ᵥ v = (1 : ℝ) • v := by
  rw [hubD_eigenvalue_iff]
  norm_num

end Coelestis.CondensedMatter.Test
