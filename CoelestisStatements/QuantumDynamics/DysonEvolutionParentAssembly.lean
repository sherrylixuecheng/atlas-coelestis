import CoelestisStatements.QuantumDynamics.DysonEvolution

/-! Compatibility parent assembly. Dyson interior ODE only. This compatibility wrapper does not assert a Magnus expansion or a sharp π criterion. -/
set_option autoImplicit false
namespace Coelestis.QuantumDynamics

theorem dysonEvolution_parent_assembly : _ := dysonEvolution_initial_and_ode

end Coelestis.QuantumDynamics
