import Mathlib

/-!
# CD-24 · Characteristic polynomial of the off-diagonal Bogoliubov block

For a finite matrix A connecting the two Majorana sublattices, the
real symmetric Bogoliubov block has off-diagonal entries A and Aᵀ.
Block elimination gives the characteristic polynomial of AᵀA
evaluated at λ². Continuity includes the zero spectral parameter.
The many-body occupation convention is outside this result.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix

namespace Coelestis.CondensedMatter

noncomputable def isingBogoliubovBlock {ι : Type*} (A : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks 0 A Aᵀ 0

theorem ising_bogoliubov_determinant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (t : ℝ) :
    det (fromBlocks (t • (1 : Matrix ι ι ℝ)) (-A) (-Aᵀ) (t • 1)) =
      det (t ^ 2 • (1 : Matrix ι ι ℝ) - Aᵀ * A) := by
  sorry
theorem ising_bogoliubov_charpoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) :
    (isingBogoliubovBlock A).charpoly =
      (Aᵀ * A).charpoly.comp (Polynomial.X ^ 2) := by
  sorry
end Coelestis.CondensedMatter
