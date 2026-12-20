import CoelestisStatements.Plasma.WoltjerParentAssembly

/-! Compatibility parent assembly. The compact-model Woltjer parent assembly is re-exported with its existing scoped hypotheses. -/
set_option autoImplicit false
namespace Coelestis.Plasma

theorem woltjer_assembly_parent : _ := woltjer_parent_assembly

end Coelestis.Plasma
