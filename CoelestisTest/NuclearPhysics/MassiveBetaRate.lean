import Coelestis.NuclearPhysics.MassiveBetaRate

/-! NP-04 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.NuclearPhysics.Test

-- Known answer: the bounds coincide at m = 0 and give the Sargent value 32/30.
example : massiveBetaRate 1 2 0 = 16 / 15 := by
  have h := massive_beta_rate_bounds (K := 1) (E₀ := 2) (m := 0)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  linarith [h.1, h.2]

-- Non-vacuity and the counterexample: m = 1, E₀ = 2 is strictly below 16/15.
example : massiveBetaRate 1 2 1 < 16 / 15 := by
  have h := massive_beta_rate_lt_sargent (K := 1) (E₀ := 2) (m := 1)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Coelestis.NuclearPhysics.Test
