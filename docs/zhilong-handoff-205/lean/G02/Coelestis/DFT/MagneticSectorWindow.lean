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
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hDiff : ∀ m : ℤ, ((m : ℝ) / r + a) ^ 2 - (-1 / r + a) ^ 2 =
      ((m : ℝ) ^ 2 - 1 + 2 * ((m : ℝ) + 1) * (r * a)) / r ^ 2 :=
    fun m => MagHK.Ordering.sector_difference (m : ℝ) a r hr.ne'
  constructor
  · intro h
    have h1 := h 1 (by norm_num) (by norm_num)
    have h2 := h (-2) (by norm_num) (by norm_num)
    rw [hDiff] at h1 h2
    have h1' := (div_pos_iff_of_pos_right hr2).mp h1
    have h2' := (div_pos_iff_of_pos_right hr2).mp h2
    push_cast at h1' h2'
    constructor <;> linarith
  · rintro ⟨hLow, hHigh⟩ m hm0 hm1
    rw [hDiff]
    apply div_pos _ hr2
    have hCases : 1 ≤ m ∨ m ≤ -2 := by omega
    rcases hCases with hm | hm
    · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_pos (show (0 : ℝ) < m + 1 by linarith) hLow]
    · have hmR : (m : ℝ) ≤ -2 := by exact_mod_cast hm
      nlinarith [mul_pos (show (0 : ℝ) < -(m + 1) by linarith)
        (show (0 : ℝ) < 1 - m - 2 * (r * a) by linarith)]

end Coelestis.DFT
