import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# RT-08 · Kramers escape rate in the spatial-diffusion regime

Kramers (1940), §5, equation (25), in angular-frequency notation. The well and the
barrier are treated as harmonic to leading order. The well angular frequency is `ωWell`
and `ωBarrier` is the positive frequency obtained from the magnitude of the inverted
barrier curvature (both curvatures are divided by mass). The friction per mass is `γ`,
inverse thermal energy is `β = 1/(k_B T)`, and the barrier height is `ΔU`.

The linearized barrier equations are `q' = v` and `v' = ωBarrier² q − γ v`.
Their growing mode has positive rate `λ` satisfying `λ(λ + γ) = ωBarrier²`.
The continuum flux-over-population calculation is assumed through its harmonic
formula: the rate equals the one-way thermal crossing rate times
`√(λ/(λ + γ))`. Completing the square gives the unique positive root,
and the root equation reduces the square-root transmission factor to `λ/ωBarrier`.
Rationalizing the root and sending inverse friction to zero gives the overdamped limit.

The quasi-stationary boundary conditions and harmonic evaluation of the continuum
integrals, the error in the high-barrier approximation, and low-friction energy
diffusion and turnover are outside this model.
-/

namespace Coelestis.RateTheory

open Filter Topology

/-- The unstable angular frequency of the linearized damped inverted oscillator. -/
noncomputable def kramersReactiveFrequency (ωBarrier γ : ℝ) : ℝ :=
  Real.sqrt ((γ / 2) ^ 2 + ωBarrier ^ 2) - γ / 2

/-- The one-way thermal crossing rate in the harmonic approximation at the well. -/
noncomputable def kramersThermalRate (ωWell β ΔU : ℝ) : ℝ :=
  (ωWell / (2 * Real.pi)) * Real.exp (-(β * ΔU))

/-- The spatial-diffusion approximation to the escape rate. -/
noncomputable def kramersEscapeRate (ωWell ωBarrier γ β ΔU : ℝ) : ℝ :=
  (kramersReactiveFrequency ωBarrier γ / ωBarrier) * kramersThermalRate ωWell β ΔU

/-- The characteristic equation of the inverted barrier has exactly one positive root. -/
theorem kramersReactiveFrequency_iff (ωBarrier γ reactive : ℝ)
    (hBarrier : 0 < ωBarrier) (hFriction : 0 ≤ γ) :
    (0 < reactive ∧ reactive * (reactive + γ) = ωBarrier ^ 2) ↔ reactive = kramersReactiveFrequency ωBarrier γ := by
  sorry

/-- The assumed harmonic flux-over-population formula gives Kramers' explicit rate. -/
theorem kramersEscapeRate_eq_of_flux (ωWell ωBarrier γ β ΔU reactive rate : ℝ)
    (hBarrier : 0 < ωBarrier) (hFriction : 0 ≤ γ) (hGrowing : 0 < reactive)
    (hCharacteristic : reactive * (reactive + γ) = ωBarrier ^ 2)
    (hFlux : rate = Real.sqrt (reactive / (reactive + γ)) * kramersThermalRate ωWell β ΔU) :
    rate = kramersEscapeRate ωWell ωBarrier γ β ΔU := by
  sorry

/-- As friction tends to infinity, the rate times friction tends to
the well-barrier frequency prefactor times the thermal exponential. -/
theorem kramersEscapeRate_overdamped (ωWell ωBarrier β ΔU : ℝ) (hBarrier : 0 < ωBarrier) :
    Tendsto (fun γ => γ * kramersEscapeRate ωWell ωBarrier γ β ΔU) atTop
      (𝓝 (ωBarrier * kramersThermalRate ωWell β ΔU)) := by
  sorry

end Coelestis.RateTheory
