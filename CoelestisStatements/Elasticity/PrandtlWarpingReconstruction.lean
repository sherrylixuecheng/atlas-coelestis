import ContinuumMechanics.Elastostatics.Torsion
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# EA-19 · Saint–Venant warping reconstructed from the Prandtl stress function

On an open convex Cartesian domain, a supplied C³ Prandtl stress function
with no axial derivative and planar Laplacian `−2μα` gives a C³ warping
function with no axial derivative and zero planar Laplacian. The native
Saint–Venant displacement realizes the supplied Prandtl shear stresses and
has zero body-force-free Navier–Lamé residual. Convexity allows integrating
the compatible strain-to-warping 1-form. The setting includes open convex
cylinders; no boundary conditions or existence of the Prandtl input are assumed.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open ContinuumMechanics.Korn ContinuumMechanics.Torsion ContinuumMechanics.NavierLame

local notation "V₃" => Fin 3 → ℝ

/-- The Poisson equation for a supplied axially independent Prandtl function
is sufficient for a harmonic warping, exact torsion shear and strong equilibrium. -/
theorem prandtl_reconstructs_torsion_warping {Ω : Set V₃}
    (hConvex : Convex ℝ Ω) (hOpen : IsOpen Ω) (μ α : ℝ) (hμ : μ ≠ 0) (hα : α ≠ 0)
    (Φ : V₃ → ℝ) (hΦ : ContDiffOn ℝ 3 Φ Ω)
    (hAxial : ∀ x ∈ Ω, pd Φ 2 x = 0)
    (hPoisson : ∀ x ∈ Ω, planeLap Φ x = -2 * μ * α) :
    ∃ ψ : V₃ → ℝ, ContDiffOn ℝ 3 ψ Ω ∧
      ∀ x ∈ Ω, pd ψ 2 x = 0 ∧ planeLap ψ x = 0 ∧
        2 * μ * strain (disp α ψ) 0 2 x = pd Φ 1 x ∧
        2 * μ * strain (disp α ψ) 1 2 x = -pd Φ 0 x ∧
        ∀ (lam : ℝ) (i : Fin 3), res lam μ (disp α ψ) i x = 0 := by
  sorry

end Coelestis.Elasticity
