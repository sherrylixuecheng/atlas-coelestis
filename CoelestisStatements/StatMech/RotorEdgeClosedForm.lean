import Weight
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# SM-29 (extension draft) · Closed form of the rotor edge Taylor coefficients

**Theory and setting.** The rational coefficients `PC621Weight.edgeTaylor n l k` of the normalized
bond eigenvalue of an `n`-component rotor in the harmonic channel `l`, defined upstream by a
recurrence in `k` from the leading coefficient `PC621Weight.leading n l`.

**Result.** For `n ≥ 1`, `edgeTaylor n l k = 1 / (2ᵏ k! ∏_{j < l + k} (n + 2j))`. This is the
coefficient
of `J^(l + 2k)` obtained from Gaussian moments of a degree-`l` harmonic polynomial, which
identifies the upstream recurrence with the spherical integral `E[e^{J s·x} Y_l(s)] / Y_l(x)`.

**Proof sketch.** Induction on `l` for `k = 0`, then on `k`. The recurrence factor
`4 (k + 1)(l + n/2 + k)` equals `2 (k + 1) (n + 2(l + k))`.

**Not covered.** The Gaussian-moment identity itself, which is proved on paper only.

Catalogue id: SM-29. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.StatMech

open Finset

/-- Closed form of the edge Taylor coefficients. -/
theorem rotor_edgeTaylor_closed_form (n l k : ℕ) (hDimension : 1 ≤ n) :
    PC621Weight.edgeTaylor n l k =
      1 / (2 ^ k * (k.factorial : ℚ) * ∏ j ∈ Finset.range (l + k), ((n : ℚ) + 2 * j)) := by
  sorry

end Coelestis.StatMech
