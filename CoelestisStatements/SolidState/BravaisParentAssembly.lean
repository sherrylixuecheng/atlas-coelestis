import CoelestisStatements.SolidState.BravaisPartialAssembly

/-! Compatibility parent assembly. The available Selling, centering, and Gram results are re-exported without asserting the full fourteen-type Bravais classification. -/
set_option autoImplicit false
namespace Coelestis.SolidState

theorem bravais_parent_assembly : _ := bravais_partial_assembly_selling_centering_gram

end Coelestis.SolidState
