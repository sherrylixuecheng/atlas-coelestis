import Coelestis.GeneralRelativity.FiniteNullCongruenceArea

/-!
# GR-48 · Tests

The bound is applied to the round cone `J = (1 - s)²`, regular on `[0, 1)`, where it is an equality.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

open Set in
/-- The round cone satisfies every hypothesis of the density bound at `t = 1/2`. -/
example : (1 - 0 : ℝ) ^ 2 * (1 - 1 / 2) ^ 2 ≤ (1 - 1 / 2 : ℝ) ^ 2 * 1 ^ 2 := by
  obtain ⟨hExpansion, hRiccati, hTransport, -, -⟩ := round_cone_density_decreases
  refine null_density_ge_of_regular_before (m := 2) (J := fun s => (1 - s) ^ 2)
    (by norm_num) hExpansion ?_ (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_ ?_
  · intro s hs
    simpa using hRiccati s hs
  · exact ((continuous_const.sub continuous_id).pow 2).continuousOn
  · exact fun s _ => sq_nonneg _
  · exact fun s hs => hTransport s ⟨hs.1.le, by linarith [hs.2]⟩

/-- Known answer: the area density falls from one to a quarter at `s = 1/2`. -/
example : (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num

end CoelestisTest.GeneralRelativity
