import CoelestisStatements.AMOPhysics.FanoLineShape
import CoelestisStatements.AMOPhysics.FanoChannelElimination

/-!
# AM-61 · AM-28 scope-closed algebraic Fano profile with finite channels

This statement closes only the normalized one-pole algebra and the finite diagonal
channel elimination.  The direct amplitude has already been divided out, so the
normalized amplitude is `1 + r / (epsilon + i)`, with real reduced detuning
`epsilon`, real asymmetry parameter `q = Re r`, and the phase condition
`Im r = -1`.  Channel energies are real, the channel set is finite, and the
spectral parameter lies in the upper half-plane.  No scattering matrix or
continuum boundary-value derivation is asserted.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.AMOPhysics

theorem fano_scope_closed {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g : ι → ℂ) (z : ℂ) (E₀ : ℝ)
    (a : ℂ) (b : ι → ℂ) (epsilon q : ℝ) (r : ℂ)
    (hz : 0 < z.im)
    (hDiscrete : (z - E₀) * a - ∑ j, (starRingEnd ℂ (g j)) * b j = 1)
    (hChannel : ∀ j, (z - E j) * b j = g j * a)
    (hAmplitude : a = fanoAmplitude epsilon r)
    (hq : r.re = q) (hPhase : r.im = -1) :
    a = 1 / (z - E₀ - fanoChannelShift E g z) ∧
      Complex.normSq a = (q + epsilon) ^ 2 / (1 + epsilon ^ 2) := by
  sorry

end Coelestis.AMOPhysics
