import CoelestisStatements.AMOPhysics.FanoChannelElimination

/-!
# AM-29 · Optical resolvent matrix element in a finite Friedrichs model

A transition excites both the discrete level and the diagonal channels.
Eliminating the channels with this source yields a direct response plus
a product of two dressed transition vertices over the common resonance
denominator. The source and observed transition can be different, and
each can address the channels with arbitrary complex weights. A
continuum boundary limit and identification with the measured Fano
intensity require additional hypotheses.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.AMOPhysics

/-- The source corrected by excitation through the diagonal channels. -/
noncomputable def fanoDrivenVertex {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g src : ι → ℂ) (z d : ℂ) : ℂ :=
  d + ∑ j, (starRingEnd ℂ (g j)) * src j / (z - E j)

/-- The inhomogeneous channel equations uniquely determine all amplitudes
for positive imaginary spectral parameter. -/
theorem fano_driven_channel_solution {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g src : ι → ℂ) (E₀ : ℝ) (z d a : ℂ) (b : ι → ℂ)
    (hz : 0 < z.im) :
    ((z - E₀) * a - ∑ j, (starRingEnd ℂ (g j)) * b j = d ∧
      ∀ j, (z - E j) * b j = g j * a + src j) ↔
    (a = fanoDrivenVertex E g src z d / (z - E₀ - fanoChannelShift E g z) ∧
      ∀ j, b j = (g j * a + src j) / (z - E j)) := by
  sorry

/-- The observed transition separates into a direct channel sum and a
resonant correction with independently dressed input and output vertices. -/
theorem fano_driven_optical_response {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (g src obs : ι → ℂ) (E₀ : ℝ) (z d o a : ℂ) (b : ι → ℂ)
    (hz : 0 < z.im)
    (hd : (z - E₀) * a - ∑ j, (starRingEnd ℂ (g j)) * b j = d)
    (hc : ∀ j, (z - E j) * b j = g j * a + src j) :
    (starRingEnd ℂ o) * a + ∑ j, (starRingEnd ℂ (obs j)) * b j =
      (∑ j, (starRingEnd ℂ (obs j)) * src j / (z - E j)) +
        ((starRingEnd ℂ o) + ∑ j, (starRingEnd ℂ (obs j)) * g j / (z - E j)) *
          (fanoDrivenVertex E g src z d / (z - E₀ - fanoChannelShift E g z)) := by
  sorry

end Coelestis.AMOPhysics
