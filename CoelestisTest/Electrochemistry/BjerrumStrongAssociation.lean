import Coelestis.Electrochemistry.BjerrumStrongAssociation

/-! # Bjerrum strong-association checks

At the threshold `a = L/2` the pair integral is empty, so `K_A = 0`, and the lower bound
collapses to `0` there. Unit `N_A` and contact distance satisfy the hypotheses of the
strong-association limit, and `L = 10`, `a = 1` satisfies those of the upper bound. -/

set_option autoImplicit false

namespace CoelestisTest.Electrochemistry

open Coelestis.Electrochemistry Real Filter Topology

/-- Known answer: no associated separations at the threshold `a = L/2`. -/
example (N_A L : ℝ) : bjerrumAssociationConstant N_A L (L / 2) = 0 := by
  simp [bjerrumAssociationConstant]

/-- Known answer: the lower bound is `0` at the threshold `L = 2`, `a = 1`. -/
example : (1 ^ 4 * exp (2 / 1) - (2 / 2) ^ 4 * exp 2) / 2 = (0 : ℝ) := by
  norm_num

/-- Non-vacuity of the lower bound at the threshold. -/
example : (1 ^ 4 * exp (2 / 1) - (2 / 2) ^ 4 * exp 2) / 2 ≤
    ∫ r in (1 : ℝ)..2 / 2, r ^ 2 * exp (2 / r) :=
  bjerrum_pair_integral_lower one_pos (by norm_num)

/-- Non-vacuity of the upper bound at `L = 10`, `a = 1`. -/
example : ∫ r in (1 : ℝ)..10 / 2, r ^ 2 * exp (10 / r) ≤
    (1 ^ 4 / 10 + 8 * 1 ^ 5 / 10 ^ 2) * exp (10 / 1) + 10 ^ 3 * exp 10 / 10 :=
  bjerrum_pair_integral_upper one_pos (by norm_num)

/-- Non-vacuity of the strong-association limit with unit constants. -/
example : Tendsto (fun L => bjerrumAssociationConstant 1 L 1 /
    (4 * π * 1 * 1 ^ 4 * exp (L / 1) / L)) atTop (𝓝 1) :=
  bjerrum_strong_association one_pos one_pos

end CoelestisTest.Electrochemistry
