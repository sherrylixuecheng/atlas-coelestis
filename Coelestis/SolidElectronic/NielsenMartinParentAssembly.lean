import Coelestis.SolidElectronic.QuantumStress
set_option autoImplicit false
namespace Coelestis.SolidElectronic
/-! Human reference: Nielsen and Martin, Phys. Rev. B 32 (1985), 3780--3791,
https://doi.org/10.1103/PhysRevB.32.3780. This parent assembly exposes the
finite-dimensional Hellmann--Feynman stress theorem; continuum periodic
Hamiltonians and thermodynamic limits remain outside the contract. -/
theorem nielsen_martin_parent_stress : _ := by
  exact nm_stress_theorem
end Coelestis.SolidElectronic
