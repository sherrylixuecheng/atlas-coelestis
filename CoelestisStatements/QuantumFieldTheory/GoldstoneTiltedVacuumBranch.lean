import CoelestisStatements.QuantumFieldTheory.GoldstoneTiltedQuartic
import Mathlib.Topology.Order.IntermediateValue

/-!
# QF-11 · Selecting a quartic vacuum with a linear source

An external source of positive strength in a given unit direction
selects a unique minimum of the real radial quartic potential.
The equilibrium radius solves the scalar cubic branch outside the
unperturbed sphere. Comparing its factorized derivative with the
source strength bounds the radial displacement. The Hessian on
directions orthogonal to the source has curvature equal to the
source strength divided by the selected radius.

This is a classical order-parameter calculation in a real
inner-product space. It concerns the explicitly tilted potential;
the quantum spectral theorem is a separate question. For symmetry
breaking context see Goldstone, Salam and Weinberg (1962),
DOI 10.1103/PhysRev.127.965.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace InnerProductSpace

namespace Coelestis.QuantumFieldTheory

/-- Every positive source strength meets the exterior branch of the
cubic within the linear displacement bound. -/
theorem goldstone_tilted_radius_exists (coupling r η : ℝ) (hCoupling : 0 < coupling) (hr : 0 < r) (hη : 0 < η) :
    ∃ t : ℝ, r < t ∧ t - r ≤ η / (8 * coupling * r ^ 2) ∧ 4 * coupling * t * (t ^ 2 - r ^ 2) = η := by
  sorry

/-- The exterior branch gives a strict global minimum and its exact
source-dependent transverse curvature. -/
theorem goldstone_tilted_vacuum_branch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (coupling r η : ℝ) (e : E) (he : ‖e‖ = 1) (hCoupling : 0 < coupling) (hr : 0 < r) (hη : 0 < η) :
    ∃ t : ℝ, r < t ∧ t - r ≤ η / (8 * coupling * r ^ 2) ∧ 4 * coupling * t * (t ^ 2 - r ^ 2) = η ∧
      (∀ x : E, x ≠ t • e →
        goldstoneTiltedQuartic coupling r (η • e) (t • e) < goldstoneTiltedQuartic coupling r (η • e) x) ∧
      ∀ u : E, ⟪e, u⟫_ℝ = 0 →
        fderiv ℝ (fderiv ℝ (goldstoneTiltedQuartic coupling r (η • e))) (t • e) u u =
          η / t * ‖u‖ ^ 2 := by
  sorry

end Coelestis.QuantumFieldTheory
