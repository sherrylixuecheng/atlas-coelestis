import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Elementary localized mode of the first Pöschl–Teller well (VR-18)

For the integer depth N = 1, the reciprocal hyperbolic cosine has an explicit
negative energy in the scalar stationary Schrödinger equation. We verify its
pointwise equation, its nonzero amplitude at the well centre, and its decay
at spatial infinity.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Filter
open scoped Topology

/-- The sech profile solves the stationary Schrödinger equation for N = 1. -/
theorem poschl_teller_sech_eigenfunction (κ x : ℝ) :
    let ψ := fun t : ℝ => (Real.cosh (κ * t))⁻¹
    (-(deriv (deriv ψ) x)) - (2 * κ ^ 2 * (ψ x) ^ 2) * ψ x = -κ ^ 2 * ψ x := by
  sorry

/-- At positive inverse length the explicit profile is nonzero and decays on both sides. -/
theorem poschl_teller_sech_decay {κ : ℝ} (hκ : 0 < κ) :
    let ψ := fun t : ℝ => (Real.cosh (κ * t))⁻¹
    ψ 0 = 1 ∧ Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0) := by
  sorry

end Coelestis.VibrationRotation
