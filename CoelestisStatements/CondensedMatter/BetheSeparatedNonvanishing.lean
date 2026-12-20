import CoelestisStatements.CondensedMatter.BetheAnsatzEigenvector
import Mathlib.LinearAlgebra.Vandermonde

/-!
# CD-04 · Nonvanishing from separated coordinate boxes

For the finite periodic spin-half XXX coordinate ansatz, assume (m^2 le L),
distinct nonzero quasi-momenta, and a nonzero identity-sorted scattering
amplitude. Assign each coordinate its own ordered block of (m) sites.
The tensor product of the Vandermonde inverses extracts the identity term
from the wave values on this box. The winding equations are needed separately
for the eigenvector equation. Singular roots, shorter rings, existence of
roots, and completeness are outside the scope.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Regular distinct quasi-momenta produce a nonzero coordinate Bethe state
on a ring with at least (m^2) sites. -/
theorem bethe_separated_state_ne_zero {L m : ℕ} (hL : m * m ≤ L)
    (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0) (hDistinct : Function.Injective z)
    (hRegular : ∀ i j, i < j → bethePairNumerator (z i) (z j) ≠ 0) :
    xxxSectorState (L := L) (betheBulkWave z (betheScatteringAmplitude z)) ≠ 0 := by
  sorry

end Coelestis.CondensedMatter
