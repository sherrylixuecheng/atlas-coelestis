import CoelestisStatements.CondensedMatter.GLInterfaceWindowCoercivity
import CoelestisStatements.CondensedMatter.GLInterfaceTransition

/-!
# CD-20 · Sign of the planar surface-energy infimum

The uniform bound gives strict positivity without a minimizing profile.
Above criticality the negative trial bounds the real infimum only when
the admissible set is bounded below; state that condition explicitly.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter

theorem gl_subcritical_infimum_pos {κ : ℝ} (hk : 0 < κ)
    (h : κ < 1 / Real.sqrt 2) :
    BddBelow (glInterfaceEnergies κ) ∧ 0 < sInf (glInterfaceEnergies κ) := by
  sorry

theorem gl_critical_infimum :
    sInf (glInterfaceEnergies (1 / Real.sqrt 2)) = 0 := by
  sorry

theorem gl_supercritical_infimum_neg {κ : ℝ} (h : 1 / Real.sqrt 2 < κ)
    (hb : BddBelow (glInterfaceEnergies κ)) :
    sInf (glInterfaceEnergies κ) < 0 := by
  sorry

end Coelestis.CondensedMatter
