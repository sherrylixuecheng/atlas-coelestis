import CoelestisStatements.Response.Rosenfeld
import QM.Finite.Kubo
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # RS-14 · Switched microscopic response and the Rosenfeld trace

In a finite energy eigenbasis use the pure stationary reference level and
Hermitian Cartesian electric and magnetic dipoles. For each finite time window,
actual driven Schrödinger propagators exist for the two real quadratures of
the switched magnetic field. The sum of the coupling derivatives of the
electric observables is their complex Kubo trace. Taking the observation
window to infinity at fixed positive switch rate gives the damped two-pole
trace. Only after that limit is the switch rate sent to zero from above, off
both transition poles. The result gives the existing normalized Rosenfeld
weight. Macroscopic propagation and physical unit prefactors lie outside
this finite model. -/

set_option autoImplicit false

open Matrix Filter MeasureTheory
open scoped Topology

namespace Coelestis.Response

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal density of the stationary reference level. -/
def rosenfeldReferenceDensity (g : ι) : Matrix ι ι ℂ :=
  diagonal fun i => if i = g then 1 else 0

/-- The real and imaginary parts give the two real drive envelopes at a
positive time lag. -/
noncomputable def rosenfeldSwitch (η ω u : ℝ) : ℂ :=
  Complex.exp (Complex.mk (-η) ω * u)

/-- The finite-history complex Kubo trace for coupling to the negative
magnetic dipoles. -/
noncomputable def rosenfeldSwitchedTrace (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ)
    (g : ι) (η ω T : ℝ) : ℂ :=
  ∑ a, ∫ s in (0 : ℝ)..T, rosenfeldSwitch η ω (T - s) *
    QM.Finite.retardedSusceptibility (diagonal fun i => (e i : ℂ))
      (rosenfeldReferenceDensity g) (μ a) (-m a) (T - s)

/-- The two-sided spectral trace at positive switch rate. -/
noncomputable def rosenfeldDampedTrace (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ)
    (g : ι) (η ω : ℝ) : ℂ :=
  ∑ n ∈ Finset.univ.erase g,
    ((∑ a, μ a g n * m a n g) / Complex.mk (e n - e g - ω) (-η) +
     (∑ a, μ a n g * m a g n) / Complex.mk (e n - e g + ω) η)

/-- The two actual real magnetic drives yield the finite complex trace as
a derivative of the sum of electric observables. -/
theorem rosenfeld_exists_switched_propagators
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (hm : ∀ a, (m a).IsHermitian) (η ω T : ℝ) (hT : 0 ≤ T) :
    let H := diagonal fun i => (e i : ℂ)
    let ρ := rosenfeldReferenceDensity g
    let fc s := (rosenfeldSwitch η ω (T - s)).re
    let fs s := (rosenfeldSwitch η ω (T - s)).im
    ∃ Uc Us : Fin 3 → ℝ → ℝ → Matrix ι ι ℂ,
      (∀ a k, QM.Finite.IsDrivenPropagator H (-m a) fc k T (Uc a k) ∧
        QM.Finite.IsDrivenPropagator H (-m a) fs k T (Us a k)) ∧
      HasDerivAt (fun k => ∑ a,
        (QM.Finite.expect ρ (star (Uc a k T) * μ a * Uc a k T) +
          Complex.I * QM.Finite.expect ρ (star (Us a k T) * μ a * Us a k T)))
        (rosenfeldSwitchedTrace e μ m g η ω T) 0 := by
  sorry

/-- First take the observation-time limit with strictly positive switching. -/
theorem rosenfeld_switchedTrace_tendsto_atTop
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι)
    (η ω : ℝ) (hη : 0 < η) :
    Tendsto (rosenfeldSwitchedTrace e μ m g η ω) atTop
      (𝓝 (rosenfeldDampedTrace e μ m g η ω)) := by
  sorry

/-- The right-hand switch-off limit, after the observation-time limit,
gives the undamped trace and the normalized Rosenfeld coefficient. -/
theorem rosenfeld_dampedTrace_tendsto_zero
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (ω : ℝ)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian)
    (hoff : ∀ n ≠ g, (e n - e g - ω) ≠ 0 ∧ (e n - e g + ω) ≠ 0) :
    Tendsto (fun η => rosenfeldDampedTrace e μ m g η ω) (𝓝[>] 0)
      (𝓝 (mixedDipoleResponseTrace e μ m g ω)) ∧
    Tendsto (fun η => (ω / 2) * (rosenfeldDampedTrace e μ m g η ω).im) (𝓝[>] 0)
      (𝓝 (∑ n ∈ Finset.univ.erase g,
        ω ^ 2 * rotatoryStrength μ m g n / ((e n - e g) ^ 2 - ω ^ 2))) := by
  sorry

end Coelestis.Response
