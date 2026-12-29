import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialMomentumAssembly

/-!
# FL-20 · Cartesian momentum of continuous horizontal modes

The continuous horizontal spectral multiplier solves the kinetic evolution
for the longitudinal velocity, transverse velocity and temperature.
Reconstruction in the two divergence-free velocity polarizations gives the
Cartesian momentum and temperature equations at each nonzero horizontal
wavevector. The pressure coefficient follows from the same projection,
with either sign of the vertical wave number. The physical-horizontal
coefficient trajectory has explicit Fourier representatives satisfying
these equations.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal Matrix NNReal lp

namespace Coelestis.ContinuumMechanics

/-- Cartesian Fourier momentum, temperature, and pressure equations for a
kinetic modal trajectory at time `t`. The horizontal wave number is angular. -/
def RayleighContinuousCartesianModeAt (Pr Ra t : ℝ) (q : RayleighContinuousFrequency)
    (z : ℝ) (F : ℝ → RayleighContinuousFibre) : Prop :=
    let x := q.1 0
    let y := q.1 1
    let a := rayleighContinuousA q
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    let A := fun τ => (F τ).1 0
    let B := fun τ => (F τ).2
    let T := fun τ => (F τ).1 1
    let U := fun τ => (l.1 : ℂ) * A τ + (r.1 : ℂ) * B τ
    let V := fun τ => (l.2.1 : ℂ) * A τ + (r.2.1 : ℂ) * B τ
    let W := fun τ => (l.2.2 : ℂ) * A τ
    let P := (((-(Pr * Ra * z / a) : ℝ) : ℂ) * Complex.I) * T t
    (x : ℂ) * U t + (y : ℂ) * V t + (z : ℂ) * W t = 0 ∧
    HasDerivAt U (-(Complex.I * (x : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * U t) t ∧
    HasDerivAt V (-(Complex.I * (y : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * V t) t ∧
    HasDerivAt W (-(Complex.I * (z : ℂ)) * P - ((Pr * a : ℝ) : ℂ) * W t +
      ((Pr * Ra : ℝ) : ℂ) * T t) t ∧
    HasDerivAt T (W t - (a : ℂ) * T t) t ∧
    (-(a : ℂ)) * P = Complex.I * ((Pr * Ra * z : ℝ) : ℂ) * T t

/-- Convert the derived continuous-frequency multiplier into the Cartesian
Fourier momentum, temperature and pressure equations at each nonzero planar
wavevector, for either sign of the vertical wave number. -/
theorem rayleigh_continuous_momentum_mode (Pr Ra t : ℝ) (q : RayleighContinuousFrequency)
    (z : ℝ) (hz : z ^ 2 = (((q.2 : ℝ) + 1) * Real.pi) ^ 2)
    (hξ : q.1 ≠ 0) (f : RayleighContinuousFibre) :
    RayleighContinuousCartesianModeAt Pr Ra t q z
      (fun τ => rayleighContinuousMultiplier Pr Ra τ q f) := by
  sorry

/-- For arbitrary horizontal physical data in the positive vertical coefficient
Hilbert spaces, the continuous trajectory has modal representatives satisfying
the Cartesian momentum and pressure equations. The representatives share one
initial Fourier coefficient field and give the trajectory at each time. -/
theorem rayleigh_continuous_positive_physical_momentum (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    ∃ (u : ℝ≥0 → Fin 3 → H) (F : RayleighContinuousFrequency → ℝ → RayleighContinuousFibre),
      Continuous u ∧ u 0 = u₀ ∧
      (∀ t : ℝ≥0, ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ∀ (n : ℕ) (i : Fin 3),
        Fourier (u t i) ξ n = rayleighPositiveUnpack (F (ξ, n) t) i) ∧
      ∀ (q : RayleighContinuousFrequency) (t z : ℝ), q.1 ≠ 0 →
        z ^ 2 = (((q.2 : ℝ) + 1) * Real.pi) ^ 2 →
        RayleighContinuousCartesianModeAt Pr Ra t ((2 * Real.pi) • q.1, q.2) z (F q) := by
  sorry

end Coelestis.ContinuumMechanics
