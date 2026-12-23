import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Frank distortion invariance under transverse proper rotations (PS-15)

This version fixes a director-aligned frame and a two-dimensional proper rotation of its transverse axes. Under the induced transformation of the six gradient components, the splay trace, twist difference, and squared bend magnitude are invariant. The theorem covers exactly this finite-dimensional pointwise invariance identity.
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
