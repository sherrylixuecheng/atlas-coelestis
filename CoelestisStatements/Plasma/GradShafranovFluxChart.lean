import Mathlib

/-!
# PL-64 · Local chart of a regular axisymmetric flux curve (part of PL-11)

In the meridional plane, if the smooth poloidal flux has nonzero
partial derivative along the second coordinate, its level set near
the base point is a graph over the first coordinate. The coordinates
may be ordered with either the radius or height as the graph variable.
For a positive-radius base point this graph stays at positive radius
after shrinking the neighborhood. The implicit function theorem is
used locally, so critical points and relations between disconnected
components are outside the result.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open Filter
open scoped Topology ContDiff

/-- The regular level curve through the base point has a differentiable local graph. -/
theorem gradShafranov_local_flux_chart (ψ radius : ℝ × ℝ → ℝ) (u : ℝ × ℝ)
    (hψ : ContDiffAt ℝ 1 ψ u) (hRadius : 0 < radius u)
    (hRadCont : ContinuousAt radius u)
    (hTransverse : fderiv ℝ ψ u (0, 1) ≠ 0) :
    ∃ g : ℝ → ℝ, g u.1 = u.2 ∧ ContDiffAt ℝ 1 g u.1 ∧
      (∀ᶠ x in 𝓝 u.1, 0 < radius (x, g x) ∧ ψ (x, g x) = ψ u) ∧
      (∀ᶠ v in 𝓝 u, ψ v = ψ u ↔ g v.1 = v.2) := by
  sorry

end Coelestis.Plasma
