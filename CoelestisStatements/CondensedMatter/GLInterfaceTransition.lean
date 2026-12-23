import CoelestisStatements.CondensedMatter.GLWholeLineEnergy
import CoelestisStatements.CondensedMatter.GLPlanarCompetitor

/-!
# CD-20 · Planar surface-energy transition for smooth whole-line interfaces

Below the critical parameter every admissible competitor has positive
energy. At the critical value an interface attains the minimum zero.
Above it an explicit interface has negative energy. These results imply
the sign of any attained minimum. Existence of minimizers off criticality
and a uniform positive lower bound below criticality are not asserted.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- The sign comparison uses the same gradient coefficient on the two sides. -/
theorem gl_interface_transition (κ : ℝ) (hk : 0 < κ) :
    (κ < 1 / Real.sqrt 2 → ∀ E ∈ glInterfaceEnergies κ, 0 < E) ∧
    (κ = 1 / Real.sqrt 2 → IsLeast (glInterfaceEnergies κ) 0) ∧
    (1 / Real.sqrt 2 < κ → ∃ E ∈ glInterfaceEnergies κ, E < 0) := by
  sorry

/-- Trichotomy for the minimum whenever the variational problem attains it. -/
theorem gl_minimum_sign (κ E : ℝ) (hk : 0 < κ) (hm : IsLeast (glInterfaceEnergies κ) E) :
    (0 < E ↔ κ < 1 / Real.sqrt 2) ∧
    (E = 0 ↔ κ = 1 / Real.sqrt 2) ∧
    (E < 0 ↔ 1 / Real.sqrt 2 < κ) := by
  sorry

end Coelestis.CondensedMatter
