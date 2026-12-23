import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Weak deflection in the linearized Schwarzschild null orbit (GR-46)

Start from the normalized orbital equation u'' + u = 3ε u² with
unperturbed profile cos φ. The chosen symmetric first-order correction
solves the forced linear equation. The outgoing zero of the truncated
orbit gives a deflection derivative of four at ε = 0, where ε = GM/(bc²).
The solution also verifies that this angle is a zero of the truncated profile
near ε = 0.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- The symmetric first-order correction for the normalized Schwarzschild null orbit. -/
noncomputable def nullOrbitFirstCorrection (φ : ℝ) : ℝ :=
  3 / 2 - Real.cos (2 * φ) / 2

/-- Candidate outgoing cosine of the first-order profile, rationalized at ε = 0. -/
noncomputable def firstOrderNullExitCos (ε : ℝ) : ℝ :=
  -4 * ε / (1 + Real.sqrt (1 + 8 * ε ^ 2))

/-- The symmetric first-order correction solves the normalized forcing equation. -/
theorem schwarzschild_null_orbit_first_correction (φ : ℝ) :
    deriv (deriv nullOrbitFirstCorrection) φ + nullOrbitFirstCorrection φ = 3 * Real.cos φ ^ 2 := by
  sorry

/-- The symmetric first-order zero yields the weak-deflection coefficient 4. -/
theorem schwarzschild_first_order_deflection_derivative :
    HasDerivAt (fun ε => 2 * Real.arccos (firstOrderNullExitCos ε) - Real.pi) 4 0 := by
  sorry

/-- The candidate cosine solves the algebraic exit equation of the truncated orbit. -/
theorem schwarzschild_first_order_exit_equation (ε : ℝ) :
    firstOrderNullExitCos ε + ε * (2 - firstOrderNullExitCos ε ^ 2) = 0 := by
  sorry

theorem schwarzschild_first_order_profile_at_exit {ε : ℝ}
    (hε : ε ∈ Set.Icc (-(1 / 4)) (1 / 4)) :
    Real.cos (Real.arccos (firstOrderNullExitCos ε)) +
      ε * nullOrbitFirstCorrection (Real.arccos (firstOrderNullExitCos ε)) = 0 := by
  sorry

def pointLensEquation (β θ θE : ℝ) : Prop := θ ^ 2 - β * θ - θE ^ 2 = 0
noncomputable def pointLensImagePlus (β θE : ℝ) : ℝ := (β + Real.sqrt (β ^ 2 + 4 * θE ^ 2)) / 2
noncomputable def pointLensImageMinus (β θE : ℝ) : ℝ := (β - Real.sqrt (β ^ 2 + 4 * θE ^ 2)) / 2
theorem point_lens_equation_of_deflection_geometry {β θ θE α : ℝ}
    (hDeflect : α * θ = θE ^ 2) (hGeom : β = θ - α) : pointLensEquation β θ θE := by sorry
theorem point_lens_image_roots {β θE : ℝ} (hθE : 0 ≤ θE) :
    pointLensEquation β (pointLensImagePlus β θE) θE ∧ pointLensEquation β (pointLensImageMinus β θE) θE := by sorry
theorem point_lens_image_sum_product (β θE : ℝ) :
    pointLensImagePlus β θE + pointLensImageMinus β θE = β ∧ pointLensImagePlus β θE * pointLensImageMinus β θE = -θE ^ 2 := by sorry
theorem point_lens_einstein_ring_pair {θE : ℝ} (hθE : 0 ≤ θE) :
    pointLensImagePlus 0 θE = θE ∧ pointLensImageMinus 0 θE = -θE := by sorry

end Coelestis.GeneralRelativity
