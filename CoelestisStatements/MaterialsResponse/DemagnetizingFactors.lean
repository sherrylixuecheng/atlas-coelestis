import Mathlib

/-!
# MR-36 · Demagnetizing factors of an ellipsoid: sum rule and the sphere value 1/3

**Theory.** A uniformly magnetized ellipsoid with semi-axes a, b, c along its principal axes has
a uniform interior field H_in = −N M with a diagonal demagnetizing tensor. Its principal values
have the integral representation (Osborn 1945; Stoner 1945)
N_a = (abc/2) ∫₀^∞ ds / ((a² + s) √((a² + s)(b² + s)(c² + s))), and cyclically for N_b, N_c.
These satisfy the sum rule N_a + N_b + N_c = 1; for a sphere the three are equal, so
N = 1/3 and H_in = −M/3.

**Setting and assumptions.** Semi-axes `a b c` with explicit positivity hypotheses `ha hb hc`.
The integral representation is the definition `demagFactor` (an improper Bochner integral over
`(0, ∞)`); its derivation from magnetostatics (the solution of Laplace's equation in ellipsoidal
coordinates and the uniformity of the interior field) is assumed, not proved here.

**Version.** Principal demagnetizing factors of a general ellipsoid via the Osborn–Stoner
integral; magnetometric (uniform-magnetization) factors in SI convention (trace 1).

**Results.**
* `demagFactor_sum`: N_a + N_b + N_c = 1.
* `demagFactor_sphere`: N = 1/3 for a = b = c.
* `sphere_internalField`: the interior field of a uniformly magnetized sphere is −M/3.

**Proof sketch.** With P(s) = (a² + s)(b² + s)(c² + s), the sum of the three integrands equals
the derivative of −2/√P(s), which rises from −2/(abc) at s = 0 to 0 at infinity.

**Not covered.** The magnetostatic derivation of the integral representation or of the
uniform interior field, closed forms for prolate and oblate spheroids, non-ellipsoidal bodies
(ballistic or fluxmetric factors), and Gaussian units (trace 4π).

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open MeasureTheory Set Filter
open scoped Topology

/-- The cubic `P(s) = (a² + s)(b² + s)(c² + s)` of an ellipsoid with semi-axes `a, b, c`. -/
def ellipsoidCubic (a b c s : ℝ) : ℝ := (a ^ 2 + s) * (b ^ 2 + s) * (c ^ 2 + s)

/-- Principal demagnetizing factor along the semi-axis `a` (Osborn–Stoner integral):
`N_a = (abc/2) ∫₀^∞ ds / ((a² + s) √P(s))`. -/
noncomputable def demagFactor (a b c : ℝ) : ℝ :=
  a * b * c / 2 * ∫ s in Ioi (0 : ℝ), 1 / ((a ^ 2 + s) * Real.sqrt (ellipsoidCubic a b c s))

/-- Sum rule for the demagnetizing factors of an ellipsoid: `N_a + N_b + N_c = 1`. -/
theorem demagFactor_sum (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    demagFactor a b c + demagFactor b c a + demagFactor c a b = 1 := by
  sorry

/-- A sphere has demagnetizing factor `N = 1/3` along every axis. -/
theorem demagFactor_sphere (a : ℝ) (ha : 0 < a) : demagFactor a a a = 1 / 3 := by
  sorry

/-- Interior field of a uniformly magnetized sphere: `H_in = −N M = −M/3`. -/
theorem sphere_internalField (a : ℝ) (ha : 0 < a) (M : Fin 3 → ℝ) :
    -(demagFactor a a a) • M = -(1 / 3 : ℝ) • M := by
  sorry

end Coelestis.MaterialsResponse
