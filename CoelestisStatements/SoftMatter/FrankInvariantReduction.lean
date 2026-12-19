import Mathlib

/-!
# Classification of quadratic Frank densities in a director-aligned frame (PS-15)

Write the transverse gradient in trace, antisymmetric and traceless symmetric
coordinates, with two additional bend components. An ordinary quarter turn,
a transverse reflection and an eighth turn restricted to zero bend impose
linear relations on the coefficients of a general quadratic density. This
leaves three Frank distortions and the transverse minor. The result is
pointwise and does not integrate the minor to a boundary flux.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Coefficients of a general homogeneous quadratic in the six gradient components. -/
structure FrankQuadraticCoefficients where
  ss : ℝ
  tt : ℝ
  xx : ℝ
  yy : ℝ
  ee : ℝ
  ff : ℝ
  st : ℝ
  sx : ℝ
  sy : ℝ
  se : ℝ
  sf : ℝ
  tx : ℝ
  ty : ℝ
  te : ℝ
  tf : ℝ
  xy : ℝ
  xe : ℝ
  xf : ℝ
  ye : ℝ
  yf : ℝ
  ef : ℝ

/-- Density in director-aligned components. -/
noncomputable def frankQuadratic (q : FrankQuadraticCoefficients) (s t x y e f : ℝ) : ℝ :=
  q.ss * s ^ 2 + q.tt * t ^ 2 + q.xx * x ^ 2 +
  q.yy * y ^ 2 + q.ee * e ^ 2 + q.ff * f ^ 2 +
  q.st * s * t + q.sx * s * x + q.sy * s * y +
  q.se * s * e + q.sf * s * f + q.tx * t * x +
  q.ty * t * y + q.te * t * e + q.tf * t * f +
  q.xy * x * y + q.xe * x * e + q.xf * x * f +
  q.ye * y * e + q.yf * y * f + q.ef * e * f

/-- The nonchiral quadratic density reduces to the three Frank terms and a transverse minor. -/
theorem frank_quadratic_reduction (q : FrankQuadraticCoefficients)
    (quarter : ∀ s t x y e f, frankQuadratic q s t (-x) (-y) (-f) e =
      frankQuadratic q s t x y e f)
    (mirror : ∀ s t x y e f, frankQuadratic q s (-t) x (-y) e (-f) =
      frankQuadratic q s t x y e f)
    (eighth : ∀ s t x y, frankQuadratic q s t (-y) x 0 0 =
      frankQuadratic q s t x y 0 0) :
    ∀ a b c d e f : ℝ,
      frankQuadratic q (a + d) (c - b) (a - d) (b + c) e f =
        (q.ss + q.xx) * (a + d) ^ 2 + (q.tt + q.xx) * (c - b) ^ 2 +
          q.ee * (e ^ 2 + f ^ 2) - 4 * q.xx * (a * d - b * c) := by
  sorry

end Coelestis.SoftMatter
