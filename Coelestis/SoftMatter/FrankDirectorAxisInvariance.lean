import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Three-constant Frank energy under transverse rotations (PS-15)

In a frame aligned with the unit director, rotate the transverse axes via
an arbitrary two-dimensional proper rotation. Under simultaneous rotation of
gradient components and coordinate axes the transverse block is conjugated
and the bend vector is rotated. Splay, twist and squared bend remain
invariant separately. This gives the pointwise invariance of arbitrary
Frank constants in these aligned frames. Exhaustiveness and surface terms
are separate assertions.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Transverse rotations leave the three Frank distortion invariants separately fixed. -/
theorem frank_transverse_distortions_invariant (a b c d e f u v : ℝ)
    (hRotation : u ^ 2 + v ^ 2 = 1) :
    let a' := u ^ 2 * a - u * v * (b + c) + v ^ 2 * d
    let b' := u * v * (a - d) + u ^ 2 * b - v ^ 2 * c
    let c' := u * v * (a - d) + u ^ 2 * c - v ^ 2 * b
    let d' := v ^ 2 * a + u * v * (b + c) + u ^ 2 * d
    let e' := u * e - v * f
    let f' := v * e + u * f
    a' + d' = a + d ∧ c' - b' = c - b ∧ e' ^ 2 + f' ^ 2 = e ^ 2 + f ^ 2 := by
  dsimp
  constructor
  · linear_combination (a + d) * hRotation
  constructor
  · linear_combination (c - b) * hRotation
  · linear_combination (e ^ 2 + f ^ 2) * hRotation

end Coelestis.SoftMatter
