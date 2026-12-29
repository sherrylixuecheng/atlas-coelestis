import PhyslibAlpha.ClassicalFieldTheory.WaveEquation.Kirchhoff.Propagator

/-!
# EL-16 · Finite propagation and strong Huygens for both initial data

For positive wave speed in three space dimensions, if the initial displacement and
velocity vanish outside the same ball, the full Kirchhoff evolution vanishes strictly
ahead of and strictly behind the expanding shell, at both signs of time. The evolution
uses Mathlib's total derivative; on regular initial data it is the classical formula.
The strict inequalities persist on a time neighborhood, where the displacement propagator
is identically zero by Physlib's support theorems, so its time derivative vanishes as well.
-/

set_option autoImplicit false

open Filter WaveEquation.Kirchhoff
open scoped Topology

namespace Coelestis.Electromagnetism

/-- If both data are supported in one ball, Kirchhoff's evolution vanishes strictly ahead of
the outer wavefront and strictly behind the inner wavefront. -/
theorem waveEvolution_eq_zero_off_shell {c t ρ : ℝ} (hc : 0 < c) {a b : Space 3 → ℂ}
    {x₀ : Space 3} (ha : ∀ y, ρ < ‖y - x₀‖ → a y = 0)
    (hb : ∀ y, ρ < ‖y - x₀‖ → b y = 0) {x : Space 3}
    (hx : ρ + c * |t| < ‖x - x₀‖ ∨ ‖x - x₀‖ + ρ < c * |t|) :
    waveEvolution c a b t x = 0 := by
  have hRadius : ContinuousAt (fun s : ℝ => c * |s|) t :=
    continuousAt_const.mul continuousAt_id.abs
  have hZero : (fun s => wavePropagator c s a x) =ᶠ[nhds t] (fun _ => (0 : ℂ)) := by
    rcases hx with hFar | hNear
    · have hMargin : ∀ᶠ s in nhds t, ρ + c * |s| < ‖x - x₀‖ :=
        (continuousAt_const.add hRadius).eventually_lt continuousAt_const hFar
      exact hMargin.mono fun _ hs => wavePropagator_eq_zero_of_far hc ha hs
    · have hMargin : ∀ᶠ s in nhds t, ‖x - x₀‖ + ρ < c * |s| :=
        continuousAt_const.eventually_lt hRadius hNear
      exact hMargin.mono fun _ hs => wavePropagator_eq_zero_of_near hc ha hs
  have hDeriv := ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hZero).deriv
  have hVelocity : wavePropagator c t b x = 0 :=
    hx.elim (wavePropagator_eq_zero_of_far hc hb) (wavePropagator_eq_zero_of_near hc hb)
  simp only [waveEvolution, hDeriv, hVelocity, add_zero]

end Coelestis.Electromagnetism
