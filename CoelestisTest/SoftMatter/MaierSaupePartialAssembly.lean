import Coelestis.SoftMatter.MaierSaupePartialAssembly

/-! Non-vacuity and known-result checks for the restricted PS-14 assembly. -/

set_option autoImplicit false
namespace Coelestis.SoftMatter

example : maierSaupe_partial_assembly := by
  exact ⟨maierSaupe_continuum_prolate_coexistence,
    maierSaupe_signed_density_coexistence⟩

example : maierSaupe_parent_assembly := by
  exact maierSaupe_parent_assembly

end Coelestis.SoftMatter
