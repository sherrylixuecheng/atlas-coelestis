import CoelestisStatements.CondensedMatter.GLInterfaceInfimum

/-!
# CD-20 · An unconditional lower bound and the interface-energy sign

A second completion of squares bounds the density below by the derivative
of `-√2 arctan A`. This primitive is bounded, including on the normal
end where the magnetic potential can diverge. The bound applies to all
admissible competitors and all κ. Together with the existing sign
estimates it gives a finite negative infimum above the critical parameter.
Attainment away from criticality is a separate variational problem.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology

namespace Coelestis.CondensedMatter

theorem gl_planar_arctan_lower (κ f df A dA : ℝ) :
    -Real.sqrt 2 * (1 / (1 + A ^ 2) * dA) ≤ glPlanarDensity κ f df A dA := by
  sorry

theorem gl_interface_energy_lower (κ : ℝ) {E : ℝ} (hE : E ∈ glInterfaceEnergies κ) :
    -(Real.sqrt 2 * Real.pi) ≤ E := by
  sorry

theorem gl_interface_energies_bddBelow (κ : ℝ) : BddBelow (glInterfaceEnergies κ) := by
  sorry

theorem gl_supercritical_infimum_strictly_negative {κ : ℝ} (h : 1 / Real.sqrt 2 < κ) :
    sInf (glInterfaceEnergies κ) < 0 := by
  sorry

end Coelestis.CondensedMatter
