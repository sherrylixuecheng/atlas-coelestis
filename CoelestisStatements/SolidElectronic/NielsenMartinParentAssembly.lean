import CoelestisStatements.SolidElectronic.QuantumStress
set_option autoImplicit false
namespace Coelestis.SolidElectronic
/-! Human reference: Nielsen--Martin stress theorem, Phys. Rev. B 32 (1985),
3780--3791, https://doi.org/10.1103/PhysRevB.32.3780. -/
theorem nielsen_martin_parent_stress : _ := by
  exact nm_stress_theorem
end Coelestis.SolidElectronic
