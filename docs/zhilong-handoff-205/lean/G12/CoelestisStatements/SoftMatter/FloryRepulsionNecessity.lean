import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.FieldSimp

import Mathlib.Tactic.Linarith

import Mathlib.Tactic.Ring

/-!
# PS-22 · The Flory trial energy has no minimizer without repulsion

Theory: Flory trial energy `F(R) = a R²/N + b N²/R^D` with `D = d + 1`.

Results. For `a, N > 0` and `b ≤ 0`, halving the radius always lowers `F`; no positive radius is
a minimizer, so the hypothesis `b > 0` of `flory_global_minimum` is necessary. The Flory exponent
`3/(D + 2)` is below the ideal-chain value `1/2` exactly for `D > 4`, which is the reason for the
restriction `D ≤ 4` in the catalogue title although the Lean theorem holds for all `D ≥ 1`.

Proof idea: `b N²/(R/2)^D = 2^D b N²/R^D ≤ b N²/R^D` when `b ≤ 0`.
Catalogue id: PS-22. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Without repulsion, halving the radius strictly lowers the trial energy. -/
theorem flory_energy_half_lt {a b N R : ℝ} (d : ℕ) (ha : 0 < a) (hb : b ≤ 0) (hN : 0 < N)
    (hR : 0 < R) :
    a * (R / 2) ^ 2 / N + b * N ^ 2 / (R / 2) ^ (d + 1) <
      a * R ^ 2 / N + b * N ^ 2 / R ^ (d + 1) := by
  sorry

/-- For `b ≤ 0` no positive radius minimizes the Flory trial energy. -/
theorem flory_no_minimizer_of_nonpos {a b N : ℝ} (d : ℕ) (ha : 0 < a) (hb : b ≤ 0) (hN : 0 < N) :
    ¬ ∃ R : ℝ, 0 < R ∧ ∀ x : ℝ, 0 < x →
      a * R ^ 2 / N + b * N ^ 2 / R ^ (d + 1) ≤ a * x ^ 2 / N + b * N ^ 2 / x ^ (d + 1) := by
  sorry

/-- The Flory exponent falls below the ideal value `1/2` exactly above four dimensions. -/
theorem flory_exponent_lt_half_iff {D : ℝ} (hD : 0 < D) : 3 / (D + 2) < 1 / 2 ↔ 4 < D := by
  sorry

end Coelestis.SoftMatter
