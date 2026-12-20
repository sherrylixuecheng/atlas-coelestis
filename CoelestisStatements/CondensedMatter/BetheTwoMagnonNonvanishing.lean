import CoelestisStatements.CondensedMatter.BetheAnsatzEigenvector

/-!
# CD-04 · Nonvanishing of two-magnon product Bethe states

On a ring of at least three sites, two distinct quasi-momenta give a nonzero
two-magnon product state. The two spin configurations with down spins at
`(0, 1)` and `(0, 2)` cannot both have zero amplitudes. The multiplicative
Bethe equations are separately required by CD-57 to turn this state into
an eigenvector. This argument concerns the two-magnon sector.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- A finite-ring product Bethe state with two distinct quasi-momenta is nonzero. -/
theorem bethe_two_magnon_state_ne_zero {L : ℕ} (hL : 3 ≤ L) (z : Fin 2 → ℂ)
    (hDistinct : z 0 ≠ z 1) :
    xxxSectorState (L := L) (betheBulkWave z (betheScatteringAmplitude z)) ≠ 0 := by
  sorry

end Coelestis.CondensedMatter
