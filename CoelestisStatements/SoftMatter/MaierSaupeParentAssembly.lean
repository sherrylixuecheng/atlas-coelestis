import CoelestisStatements.SoftMatter.MaierSaupePartialAssembly

/-! Compatibility parent assembly. The restricted finite-quadrature and continuum/fixed-axis layers are re-exported without promoting them to the unrestricted phase diagram. -/
set_option autoImplicit false
namespace Coelestis.SoftMatter

theorem maierSaupe_compat_parent_assembly : _ := maierSaupe_parent_assembly

end Coelestis.SoftMatter
