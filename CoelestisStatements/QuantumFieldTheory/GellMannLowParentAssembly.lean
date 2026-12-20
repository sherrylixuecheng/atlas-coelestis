import CoelestisStatements.QuantumFieldTheory.GellMannLowIncomingPropagatorEndpoint
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory
/-! QF-31 parent assembly. Human reference Gell and Low (1951), doi:10.1103/PhysRev.84.350. -/
theorem gellMannLow_parent_assembly : _ := by
  exact gellMannLow_incoming_endpoint_eigenvector
end Coelestis.QuantumFieldTheory
