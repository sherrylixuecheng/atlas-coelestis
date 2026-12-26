import Coelestis.Astrophysics.ObserverLorentzFactor

/-!
# AC-12 · Tests

A boosted velocity `(5/4, 3/4)` against the rest frame gives `γ = 5/4`.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Astrophysics

open Coelestis.Astrophysics

/-- The boosted velocity differs from the rest velocity, so its Lorentz factor exceeds one. -/
example : 1 < (5 / 4 : ℝ) * 1 - inner ℝ (3 / 4 : ℝ) 0 :=
  one_lt_lorentzFactor_of_ne (by norm_num) one_pos (by norm_num) (by norm_num)
    (by intro h; have := congrArg Prod.fst h; norm_num at this)

/-- Known answer: the factor is `5/4`. -/
example : (5 / 4 : ℝ) * 1 - inner ℝ (3 / 4 : ℝ) 0 = 5 / 4 := by simp

/-- A past-directed vector has factor `-1`, so orientation is needed. -/
example : ¬ (1 ≤ (-1 : ℝ) * 1 - inner ℝ (0 : ℝ) 0) := by norm_num

end CoelestisTest.Astrophysics
