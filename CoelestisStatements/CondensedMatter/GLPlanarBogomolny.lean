import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# Planar Ginzburg–Landau square completion (CD-47)

In units where the gradient term has coefficient κ⁻², the thermodynamic
critical field contributes the linear magnetic term −√2 A′. The Gibbs energy
density plus √2 times the derivative of A f² is the sum of two squares and
(κ⁻² − 2) f′². Consequently the corrected density is nonnegative on the
type-I side. On the first-order critical equations it has the sign of
κ⁻² − 2 wherever f′ is nonzero. The interface variational problem on the
whole line and its minimizing profiles are outside this calculation.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Gibbs energy density of the one-dimensional planar model at the critical field. -/
noncomputable def glPlanarDensity (κ f df A dA : ℝ) : ℝ :=
  (κ ^ 2)⁻¹ * df ^ 2 + dA ^ 2 - Real.sqrt 2 * dA +
    (1 - f ^ 2) ^ 2 / 2 + A ^ 2 * f ^ 2

/-- Square completion with the explicit total derivative of `√2 A f²`. -/
theorem glPlanarDensity_bogomolny (κ f df A dA : ℝ) :
    glPlanarDensity κ f df A dA + Real.sqrt 2 * (dA * f ^ 2 + 2 * A * f * df) =
      (dA - (1 - f ^ 2) / Real.sqrt 2) ^ 2 +
      (Real.sqrt 2 * df + A * f) ^ 2 + ((κ ^ 2)⁻¹ - 2) * df ^ 2 := by
  sorry

/-- The corrected density of a nonstationary first-order profile is positive,
zero or negative as κ crosses its critical value. -/
theorem glPlanarDensity_bps_sign (κ f df A dA : ℝ)
    (hκ : 0 < κ) (hdf : df ≠ 0)
    (hMagnetic : dA = (1 - f ^ 2) / Real.sqrt 2)
    (hGradient : Real.sqrt 2 * df + A * f = 0) :
    let density := glPlanarDensity κ f df A dA +
      Real.sqrt 2 * (dA * f ^ 2 + 2 * A * f * df)
    (0 < density ↔ κ < 1 / Real.sqrt 2) ∧
      (density = 0 ↔ κ = 1 / Real.sqrt 2) ∧
      (density < 0 ↔ 1 / Real.sqrt 2 < κ) := by
  sorry

end Coelestis.CondensedMatter
