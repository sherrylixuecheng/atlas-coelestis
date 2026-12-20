import CoelestisStatements.Thermodynamics.CoolingParentAssembly

/-! Compatibility parent assembly. The finite-resource cooling bound is re-exported with its existing work--temperature scope. Human reference: Masanes and Oppenheim, Nat. Commun. 6 (2015), 6381, https://doi.org/10.1038/ncomms7381. -/
set_option autoImplicit false
namespace Coelestis.Thermodynamics

theorem cooling_work_ladder_parent_assembly : _ := cooling_parent_combined_bound

end Coelestis.Thermodynamics
