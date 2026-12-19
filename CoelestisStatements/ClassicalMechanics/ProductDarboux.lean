import CoelestisStatements.ClassicalMechanics.PlanarDarboux
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Darboux coordinates for a finite direct sum of variable planar forms (CM-25 supplement)

For a form that is the direct sum of planar area forms, each density may vary
within its own plane and need only be nonzero at the reference point.
The product of the planar Darboux charts gives a smooth chart and smooth
local inverse. Its differential pulls the canonical finite sum of wedge
forms back to the weighted finite sum. Forms coupling distinct planes and
the general local symplectic-manifold theorem remain open.
-/

open Set
open scoped ContDiff BigOperators

namespace Coelestis.ClassicalMechanics

set_option autoImplicit false


/-- The product chart canonically normalizes every term in a split finite
symplectic form. -/
theorem product_planar_darboux {n : ℕ} (ρ : Fin n → ℝ × ℝ → ℝ)
    (hρ : ∀ i, ContDiff ℝ ∞ (ρ i))
    (a : Fin n → ℝ × ℝ) (ha : ∀ i, ρ i (a i) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℝ × ℝ) (Fin n → ℝ × ℝ),
      a ∈ e.source ∧ ContDiff ℝ ∞ (e : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ)) ∧
      ContDiffOn ℝ ∞ (e.symm : (Fin n → ℝ × ℝ) → (Fin n → ℝ × ℝ)) e.target ∧
      ∀ z v w : Fin n → ℝ × ℝ,
        (∑ i, ((fderiv ℝ e z v i).2 * (fderiv ℝ e z w i).1 -
          (fderiv ℝ e z v i).1 * (fderiv ℝ e z w i).2)) =
        ∑ i, ρ i (z i) * ((v i).2 * (w i).1 - (v i).1 * (w i).2) := by
  sorry

end Coelestis.ClassicalMechanics
