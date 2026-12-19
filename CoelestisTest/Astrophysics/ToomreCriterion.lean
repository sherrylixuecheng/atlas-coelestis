import Coelestis.Astrophysics.ToomreCriterion

/-!
# Tests for the Toomre criterion

Fixtures with `G = 1/π`, `Σ = 1`, `c_s = 1`, so `πGΣ = 1`:
* `κ = 2` gives `Q = 2` and `ω²(k) = 4 − 2|k| + k²`, positive for every `k` (`ω²(1) = 3`);
* `κ = 1` gives `Q = 1`, and `k = 1` is a neutral mode (`ω² = 0`);
* `κ = 1/2` gives `Q = 1/2`, and `k = 1` is unstable (`ω² = −3/4`).
-/

namespace Coelestis.Astrophysics.Test

open Coelestis.Astrophysics

private lemma piG : Real.pi * (1 / Real.pi) * 1 = 1 := by
  field_simp

/-- Known answer: `Q = c_s κ/(πGΣ) = 2`. -/
example : toomreQ 1 2 (1 / Real.pi) 1 = 2 := by
  rw [toomreQ, piG]; norm_num

/-- Known answer: `ω²(1) = 4 − 2 + 1 = 3`. -/
example : toomreDispersion 1 2 (1 / Real.pi) 1 1 = 3 := by
  have : 2 * Real.pi * (1 / Real.pi) * 1 = 2 := by field_simp
  rw [toomreDispersion, this]; norm_num

/-- Non-vacuity of the stable branch: the hypotheses hold and `Q = 2 > 1`, so every mode is
stable. -/
example : ∀ k : ℝ, 0 < toomreDispersion 1 2 (1 / Real.pi) 1 k := by
  refine (toomre_stable_iff (by norm_num) (by positivity) (by norm_num) (by norm_num)).mpr ?_
  rw [toomreQ, piG]; norm_num

/-- The unstable branch is reachable: at `Q = 1/2` the mode `k = 1` has `ω² = −3/4 < 0`,
consistent with `toomre_stable_iff`. -/
example : toomreDispersion 1 (1 / 2) (1 / Real.pi) 1 1 = -3 / 4 ∧
    ¬ 1 < toomreQ 1 (1 / 2) (1 / Real.pi) 1 := by
  have : 2 * Real.pi * (1 / Real.pi) * 1 = 2 := by field_simp
  refine ⟨by rw [toomreDispersion, this]; norm_num, ?_⟩
  rw [toomreQ, piG]; norm_num

/-- Marginal stability: at `κ = 1`, `Q = 1` and `k = πGΣ/c_s² = 1` is neutral. -/
example : toomreDispersion 1 1 (1 / Real.pi) 1 1 = 0 := by
  have h := toomre_marginal_neutral_mode (cs := 1) (κ := 1) (G := 1 / Real.pi)
    (surfDensity := 1) (by norm_num) (by positivity) (by norm_num)
    (by rw [toomreQ, piG]; norm_num)
  rwa [piG, one_pow, div_one] at h

end Coelestis.Astrophysics.Test
