import Coelestis.Astrophysics.BuchdahlBound

/-!
# AC-11 · Tests

Empty space (`q = 0`, `f = 1`) satisfies every hypothesis; compactness `8/9` is the excluded value.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.Astrophysics

open Coelestis.Astrophysics

/-- The vacuum ball satisfies all hypotheses. -/
example : 2 * ((1 : ℝ) ^ 2 * 0) < 8 / 9 := by
  refine buchdahl_bound (R := 1) one_pos (f := fun _ => 1) (f₁ := fun _ => 0)
    (q := fun _ => 0) (q₁ := fun _ => 0) ?_ ?_ ?_ continuousOn_const ?_ continuousOn_const
    ?_ ?_ ?_ ?_ ?_
  · intros; norm_num
  · intro r _; exact hasDerivAt_const r 0
  · intros; exact le_rfl
  · intros; exact one_pos
  · intro r _; exact hasDerivAt_const r 1
  · intro r _; simpa using hasDerivAt_const r (0 : ℝ)
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ioc 0 1))
  · simp
  · simp

/-- Known answer: at compactness `8/9` the surface lapse is `1/3`. -/
example : √(1 - 8 / 9 : ℝ) = 1 / 3 := by
  rw [show (1 - 8 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

end CoelestisTest.Astrophysics
