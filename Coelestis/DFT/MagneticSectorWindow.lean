import MagHK.Ordering

import Mathlib.Tactic

/-!
# DF-25 · The exact window for the angular sector comparison

At radius `r > 0` write `b = r a`. The angular terms `(m/r + a)²` of all integer sectors other
than `0` and `-1` lie strictly above the term of sector `-1` if and only if `0 < b < 3/2`.
DF-25.1 assumes `0 < b < 1`, which is sufficient. The two ends are sharp: at `b = 0` sector `1`
ties with sector `-1`, and at `b = 3/2` sector `-2` ties with it.

Proof sketch: the difference is `(m + 1)(m - 1 + 2b)/r²`; test `m = 1` and `m = -2`.
This concerns the pointwise angular term only, not the spectral hypotheses of DF-25.2.
Catalogue id: DF-25. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

/-- Every sector other than `0` and `-1` lies above sector `-1` exactly for `0 < r a < 3/2`. -/
theorem other_sectors_above_minus_one_iff {a r : ℝ} (hr : 0 < r) :
    (∀ m : ℤ, m ≠ 0 → m ≠ -1 → 0 < ((m : ℝ) / r + a) ^ 2 - (-1 / r + a) ^ 2) ↔
      0 < r * a ∧ r * a < 3 / 2 := by
  have hs (m : ℤ) :
      ((m : ℝ) / r + a) ^ 2 - (-1 / r + a) ^ 2 =
        (((m : ℝ) + 1) * ((m : ℝ) - 1 + 2 * (r * a))) / r ^ 2 := by
    field_simp [hr.ne'] <;> ring
  simp only [hs, div_pos_iff_of_pos_right (sq_pos_of_pos hr)]
  constructor
  · intro h
    have hOne := h 1 (by decide) (by decide)
    have hNegTwo := h (-2) (by decide) (by decide)
    norm_num at hOne hNegTwo
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hLower, hUpper⟩ m hNonzero hNonnegOne
    have hRange : m ≤ -2 ∨ 1 ≤ m := by omega
    rcases hRange with h | h
    · have hm : (m : ℝ) ≤ -2 := by exact_mod_cast h
      exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
      exact mul_pos (by linarith) (by linarith)

end Coelestis.DFT
