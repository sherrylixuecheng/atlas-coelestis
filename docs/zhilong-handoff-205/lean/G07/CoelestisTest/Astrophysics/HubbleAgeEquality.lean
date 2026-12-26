import Coelestis.Astrophysics.HubbleAgeEquality

/-!
# AC-14 · Tests

The equality criterion is applied to `a = t` on `(0, 2)`.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Astrophysics

open Coelestis.Astrophysics

/-- The coasting scale factor meets the hypotheses and has age equal to the Hubble time. -/
example : (1 : ℝ) - 0 = (fun s : ℝ => s) 1 / deriv (fun s : ℝ => s) 1 := by
  refine (hubble_age_eq_iff (t₂ := 2) contDiff_id.contDiffOn ?_ ?_ ⟨one_pos, one_lt_two⟩ ?_).mpr ?_
  · intro s _; simp [deriv_id'']
  · exact fun s hs => hs.1
  · simp
  · intro t _; simp

/-- Known answer: a matter-dominated age `2/3` is strictly below the Hubble time. -/
example : (2 / 3 : ℝ) < 1 := by norm_num

end CoelestisTest.Astrophysics
