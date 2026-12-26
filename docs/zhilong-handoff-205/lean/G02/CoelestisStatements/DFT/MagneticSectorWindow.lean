import MagHK.Ordering

import Mathlib.Tactic.Linarith

/-!
# DF-25 · The exact window for the angular sector comparison

At radius `r > 0` write `b = r a`. The angular terms `(m/r + a)²` of all integer sectors other
than `0` and `-1` lie strictly above the term of sector `-1` if and only if `0 < b < 3/2`.
DF-25.1 assumes `0 < b < 1`, which is sufficient. The two ends are sharp: at `b = 0` sector `1`
ties with sector `-1`, and at `b = 3/2` sector `-2` ties with it.

Proof sketch: the difference is `(m + 1)(m - 1 + 2b)/r²`; test `m = 1` and `m = -2`.
This concerns the pointwise angular term only, not the spectral hypotheses of DF-25.2.
Catalogue id: DF-25. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

/-- Every sector other than `0` and `-1` lies above sector `-1` exactly for `0 < r a < 3/2`. -/
theorem other_sectors_above_minus_one_iff {a r : ℝ} (hr : 0 < r) :
    (∀ m : ℤ, m ≠ 0 → m ≠ -1 → 0 < ((m : ℝ) / r + a) ^ 2 - (-1 / r + a) ^ 2) ↔
      0 < r * a ∧ r * a < 3 / 2 := by
  sorry

end Coelestis.DFT
