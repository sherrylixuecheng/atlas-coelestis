import Coelestis.SolidElectronic.EffectiveMassSchwartzFourier
import Coelestis.SolidElectronic.EffectiveMassSlowPotential

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-! BS-09 scope-closed assembly.  This is deliberately limited to the proved
one-dimensional Schwartz/Fourier envelope and slow-potential kernel steps. -/
theorem effective_mass_scope_closed_schwartz : _ := by
  exact fourier_effectiveMassSchwartzAction

theorem effective_mass_scope_closed_slow_potential : _ := by
  exact fourier_effectiveMassSlowPotential

end Coelestis.SolidElectronic
