import Coelestis.Kinetics.ExplicitCompetitiveBinding

/-! # At symmetric unit rates all three equilibrium enzyme populations are equal. -/
namespace CoelestisTest.Kinetics

open Coelestis.Kinetics

example : ∀ f x y : ℝ, f = x → f = y → f + x + y = 3 → f = 1 ∧ x = 1 ∧ y = 1 := by
  have h := competitive_binding_equilibrium (a := 1) (b := 1) (c := 1) (d := 1) (Et := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro f x y hx hy ht
  have h' := h.2.2.2.2.2.2 f x y (by simpa using hx) (by simpa using hy) ht
  norm_num at h'
  exact h'

example : (2 : ℝ) * 1 * 1 * (-(1 + 1) * 1 - 1 * 0) +
    2 * 1 * 0 * (-1 * 1 - (1 + 1) * 0) = -4 := by
  have h := (competitive_binding_dissipation (a := 1) (b := 1) (c := 1) (d := 1)
    (x := 1) (y := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl (by norm_num))).1
  norm_num at h ⊢

end CoelestisTest.Kinetics
