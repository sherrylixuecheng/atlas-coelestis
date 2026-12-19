import DFT.Lattice.TDDFT.Frozen
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CD-42 · Two additional Hubbard dimer eigenmodes

In the imported half-filled S_z=0 basis, the antisymmetric double-occupancy
mode has energy U. The upper eigenvalue of the symmetric double-occupancy
and separated-particle block is (U+sqrt(U²+16t²))/2. An explicit vector gives
this energy for nonzero hopping, by a matrix multiplication and the
quadratic characteristic identity of the block.
-/

namespace Coelestis.CondensedMatter

open Matrix DFT.Lattice.TDDFT

/-- Antisymmetric double occupancy is an exact eigenvector at energy U. -/
theorem hubbard_dimer_antisymmetric_double (t U : ℝ) :
    hubD t U *ᵥ ![1, 0, 0, -1] = U • (![1, 0, 0, -1] : Fin 4 → ℝ) := by
  sorry

/-- The upper symmetric eigenmode has energy (U + √(U²+16t²))/2. -/
theorem hubbard_dimer_upper_symmetric {t : ℝ} (U : ℝ) (ht : t ≠ 0) :
    let E := (U + Real.sqrt (U ^ 2 + 16 * t ^ 2)) / 2
    let ψ : Fin 4 → ℝ := ![-E, 2 * t, 2 * t, -E]
    ψ ≠ 0 ∧ hubD t U *ᵥ ψ = E • ψ := by
  sorry

end Coelestis.CondensedMatter
