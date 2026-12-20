import CoelestisStatements.CondensedMatter.GLInterfaceInfimum
set_option autoImplicit false
namespace Coelestis.CondensedMatter
 theorem gl_planar_infimum_attained_of_minimizer {κ E : ℝ}
    (hmin : E ∈ glInterfaceEnergies κ)
    (hle : ∀ F, F ∈ glInterfaceEnergies κ → E ≤ F) :
    sInf (glInterfaceEnergies κ) = E := by
  have hb : BddBelow (glInterfaceEnergies κ) := ⟨E, hle⟩
  apply le_antisymm
  · exact csInf_le hb hmin
  · exact le_csInf ⟨E, hmin⟩ hle
end Coelestis.CondensedMatter
