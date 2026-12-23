import CoelestisStatements.CondensedMatter.GLWholeLineEnergy

/-!
# CD-20 · Coercivity on a unit interval of intermediate amplitude

If the amplitude stays between 1/4 and 3/4 for one unit of distance, then
the magnetic first-order equation drives the vector potential upward at a
uniform rate. A polynomial test function vanishing at the ends gives a
uniform positive bound on the integrated sum of the magnetic residual
squared and the vector potential squared. No boundary conditions on the
vector potential are used.
-/

set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology

namespace Coelestis.CondensedMatter

/-- A field whose target derivative is at least 1/4 cannot keep both its
value and its derivative residual small on a full unit interval. -/
theorem gl_unit_window_residual_lower (a : ℝ) (A dA g : ℝ → ℝ)
    (hA : ∀ x, HasDerivAt A (dA x) x) (hdA : Continuous dA)
    (hg : Continuous g) (hgMin : ∀ x ∈ Icc a (a + 1), 1 / 4 ≤ g x) :
    1 / 1024 ≤ ∫ x in a..(a + 1), (dA x - g x) ^ 2 + A x ^ 2 := by
  sorry

/-- A positive gradient coefficient gives a positive lower bound independent
of the interface. Either the amplitude changes appreciably within a unit
window or the magnetic residual bound applies throughout that window. -/
theorem gl_interface_uniform_positive (κ : ℝ) (hk : 0 < (κ ^ 2)⁻¹ - 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ E ∈ glInterfaceEnergies κ, ε ≤ E := by
  sorry

end Coelestis.CondensedMatter
