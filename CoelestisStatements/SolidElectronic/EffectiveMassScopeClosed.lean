import CoelestisStatements.SolidElectronic.EffectiveMassSchwartzFourier
import CoelestisStatements.SolidElectronic.EffectiveMassSlowPotential

set_option autoImplicit false

namespace Coelestis.SolidElectronic

/-!
# BS-09 scope-closed child

This child records the finite one-dimensional effective-mass envelope result that
is actually formalized.  It combines the real-space/Fourier identification for a
Schwartz envelope supported in a compact momentum window with the exact Fourier
scaling and L1 bound for a weak slowly varying scalar potential.  The hypotheses
are explicit: Schwartz envelopes and potentials, compact support of the envelope
transform, positive scale `δ`, and integrability of the unscaled potential.
General periodic multi-electron effective-mass theorems and microscopic Bloch
projection are outside this contract.
-/

theorem effective_mass_scope_closed_schwartz : _ := by
  exact fourier_effectiveMassSchwartzAction

theorem effective_mass_scope_closed_slow_potential : _ := by
  exact fourier_effectiveMassSlowPotential

end Coelestis.SolidElectronic
