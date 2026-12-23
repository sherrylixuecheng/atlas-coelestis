import Coelestis.AMOPhysics.FanoLineShape
import Coelestis.AMOPhysics.FanoChannelElimination

/-! AM-61 · Scope-closed algebraic Fano profile plus finite diagonal-channel elimination. -/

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
  constructor
  · exact fano_channel_elimination E g z E₀ a b hz hDiscrete hChannel
  · calc
      Complex.normSq a = fanoIntensity epsilon r := by rw [hAmplitude]; rfl
      _ = (r.re + epsilon) ^ 2 / (1 + epsilon ^ 2) :=
        fano_line_shape epsilon r hPhase
      _ = (q + epsilon) ^ 2 / (1 + epsilon ^ 2) := by rw [hq]

end Coelestis.AMOPhysics
