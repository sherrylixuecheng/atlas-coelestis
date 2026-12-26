import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.NormNum

import Mathlib.Tactic.Positivity

import Mathlib.Tactic.Ring

/-!
# IM-03 · Pairwise summation of Drude dispersion: mode bound and nonadditivity

For coupled identical Drude oscillators the zero-point shift, in units of `ħω₀/2`, is the sum of
`√(1 + x) - 1` over the eigenvalues `x` of the dimensionless coupling matrix `T`. The linear
terms cancel because `T` is traceless and the quadratic terms sum to `-tr T²/8`, which is a sum
over pairs. The cubic remainder is bounded here mode by mode, for every stable coupling
`x ≥ -1` and without a smallness condition.

`drude_trimer_not_pairwise` shows that the pair sum is not exact: three one-dimensional
oscillators with common coupling `1/2` have mode couplings `1, -1/2, -1/2`, and their shift
differs from the sum of the three pair shifts.
Not covered: the passage from the coupling matrix to its eigenvalues, retardation and higher
multipoles. Catalogue id: IM-03. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Intermolecular

/-- Zero-point shift of one mode in units of `ħω₀/2`. -/
noncomputable def drudeModeShift (x : ℝ) : ℝ := Real.sqrt (1 + x) - 1

/-- Exact cubic form of the remainder after the quadratic (pairwise) term. -/
theorem drudeModeShift_remainder {x : ℝ} (hx : -1 ≤ x) :
    drudeModeShift x - x / 2 + x ^ 2 / 8 =
      (Real.sqrt (1 + x) - 1) ^ 3 * (Real.sqrt (1 + x) + 3) / 8 := by
  sorry

/-- The remainder is at most `(3/8)|x|³` for every stable coupling. -/
theorem abs_drudeModeShift_remainder_le {x : ℝ} (hx : -1 ≤ x) :
    |drudeModeShift x - x / 2 + x ^ 2 / 8| ≤ 3 / 8 * |x| ^ 3 := by
  sorry

/-- Three mutually coupled oscillators are not described by the sum of pair shifts. The modes
of the trimer at coupling `1/2` have couplings `1, -1/2, -1/2`; a pair has `1/2, -1/2`. -/
theorem drude_trimer_not_pairwise :
    drudeModeShift 1 + 2 * drudeModeShift (-(1 / 2)) ≠
      3 * (drudeModeShift (1 / 2) + drudeModeShift (-(1 / 2))) := by
  sorry

end Coelestis.Intermolecular
