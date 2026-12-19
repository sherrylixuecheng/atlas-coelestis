import Mathlib

/-!
# Pointwise one-constant Frank energy identity (PS-28)

At a point where the unit director is e₃, its gradient has zero third row.
Write the transverse derivatives along x, y, z as the columns (a,c), (b,d),
and (e,f). Splay is a+d, twist is c−b, and the squared bend norm is e²+f².
For equal elastic constants the sum of the three squared distortions equals
the Frobenius square plus twice the determinant of the transverse x,y block.
No boundary integral or general invariant classification is proved.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

/-- Pointwise decomposition of the one-constant distortion density. -/
theorem frank_oneConstant_local_identity (K a b c d e f : ℝ) :
    (K / 2) * ((a + d) ^ 2 + (c - b) ^ 2 + (e ^ 2 + f ^ 2)) =
      (K / 2) * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2 + f ^ 2) +
        K * (a * d - b * c) := by
  sorry

end Coelestis.SoftMatter
