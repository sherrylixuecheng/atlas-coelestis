import CoelestisStatements.CondensedMatter.HeisenbergModel
import Mathlib

/-!
# CD-84 · Saturated total spin of a permutation-invariant spin state (part of CD-11)

For `N` occupied spin-half sites, a state fixed by every two-site spin
exchange has the saturated total-spin-square eigenvalue
`(N/2) (N/2 + 1)`. The proof uses the single-site Pauli squares and
the Dirac exchange identity. This applies to a constant-amplitude spin
fiber in the one-hole construction after identifying its occupied
sites with `Fin N`.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Exchange symmetry forces maximal total spin on a spin-half fiber. -/
theorem spin_half_symmetric_casimir {N : ℕ} (v : Config N → ℂ)
    (hSym : ∀ i j, swapOp i j v = v) :
    totalSpinSq v = (((N : ℂ) / 2) * ((N : ℂ) / 2 + 1)) • v := by
  sorry

end Coelestis.CondensedMatter
