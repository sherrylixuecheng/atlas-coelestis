import Coelestis.SoftMatter.FrankInvariantReduction

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Coelestis.SoftMatter

private def q : FrankQuadraticCoefficients := {
  ss := 1, tt := 1, xx := 1, yy := 1, ee := 1, ff := 1
  st := 0, sx := 0, sy := 0, se := 0, sf := 0, tx := 0, ty := 0, te := 0, tf := 0
  xy := 0, xe := 0, xf := 0, ye := 0, yf := 0, ef := 0 }

example : frankQuadratic q 2 0 0 0 1 0 = 5 := by
  norm_num [q, frankQuadratic]

example : frankQuadratic q 2 0 (-2) 0 0 0 = 8 := by
  have h := frank_quadratic_reduction q
    (by intros; simp [frankQuadratic, q] <;> ring)
    (by intros; simp [frankQuadratic, q] <;> ring)
    (by intros; simp [frankQuadratic, q] <;> ring) 0 0 0 2 0 0
  norm_num [q] at h
  exact h

end CoelestisTest.SoftMatter
