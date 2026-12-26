import Coelestis.GeneralRelativity.DoubleNullMassConstancy

/-!
# GR-10 · Tests

Flat space `r = v - u`, `F = 2`, satisfies all hypotheses and has mass zero.
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- Known answer: Schwarzschild values `r = 4`, `r_u r_v / F = -1/4` give mass one. -/
example : doubleNullMass 4 (-1) 1 4 = 1 := by norm_num [doubleNullMass]

/-- Flat space on a rectangle satisfies the vacuum equations. -/
example : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (2 : ℝ) 3,
    doubleNullMass (v - u) (-1) 1 2 = doubleNullMass (2 - 0) (-1) 1 2 := by
  refine doubleNullMass_constant (r := fun u v => v - u) (ru := fun _ _ => -1)
    (rv := fun _ _ => 1) (ruv := fun _ _ => 0) (F := fun _ _ => 2) (Fu := fun _ _ => 0)
    (Fv := fun _ _ => 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intros; norm_num
  · intro u _ v _; exact (hasDerivAt_id' u).const_sub v
  · intro u _ v _; exact (hasDerivAt_id' v).sub_const u
  · intro u _ v _; exact hasDerivAt_const u 1
  · intro u _ v _; exact hasDerivAt_const v (-1)
  · intro u _ v _; exact hasDerivAt_const u 2
  · intro u _ v _; exact hasDerivAt_const v 2
  · intro u _ v _; simpa using hasDerivAt_const u (-1 : ℝ)
  · intro u _ v _; simpa using hasDerivAt_const v (1 : ℝ)
  · intros; norm_num

end CoelestisTest.GeneralRelativity
