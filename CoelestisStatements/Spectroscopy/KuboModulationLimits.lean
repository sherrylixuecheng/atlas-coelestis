import Mathlib

/-!
# SP-13 · Kubo motional narrowing and the slow-modulation limit

For exponential covariance use the Gaussian dephasing envelope exp(−half variance).
Slow modulation measures time in units 1/Δ, with a = Δτ ≥ 1. Fast modulation
measures it in units 1/(Δ²τ), with b = (Δτ)² ∈ (0,1]. The SP-17 kernel
then has parameters (1,a) and (1/√b,b) respectively. Compare covariances
on each finite interval, then dominate both envelopes by exp(1−t) to pass
to positive-time Fourier integrals at fixed dimensionless angular frequency.
The absorptive part is the real part. The stochastic Gaussian assumption
and the dipole response law are inputs, not derived from stationarity.
The slow- and fast-modulation limits use different time units, so their
spectral widths are not compared in a single dimensionless unit.
-/

open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false
namespace Coelestis.Spectroscopy

noncomputable def kuboSlowPhase (a t : ℝ) : ℝ :=
  a ^ 2 * (Real.exp (-t / a) + t / a - 1)

noncomputable def kuboFastPhase (b t : ℝ) : ℝ :=
  t - b * (1 - Real.exp (-t / b))

noncomputable def kuboResponse (p : ℝ → ℝ) (ω : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (↑(-ω * t) * Complex.I) * ↑(Real.exp (-p t))

theorem kuboFastPhase_eq_integral {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    (∫ s in 0..t, (t - s) * ((1 / Real.sqrt b) ^ 2 * Real.exp (-s / b))) =
      kuboFastPhase b t := by
  sorry

theorem kuboSlowPhase_bounds {a t : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) :
    t - 1 ≤ kuboSlowPhase a t ∧
    Real.exp (-t / a) * (t ^ 2 / 2) ≤ kuboSlowPhase a t ∧
    kuboSlowPhase a t ≤ t ^ 2 / 2 := by
  sorry

theorem kubo_slow_gaussian {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n)
    (hlim : Tendsto a atTop atTop) (ω : ℝ) :
    Tendsto (fun n => kuboResponse (kuboSlowPhase (a n)) ω) atTop
      (𝓝 (kuboResponse (fun t => t ^ 2 / 2) ω)) := by
  sorry

theorem kubo_fast_lorentzian {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioc (0 : ℝ) 1)
    (hlim : Tendsto b atTop (𝓝 0)) (ω : ℝ) :
    Tendsto (fun n => kuboResponse (kuboFastPhase (b n)) ω) atTop
      (𝓝 (1 / (1 + (ω : ℂ) * Complex.I))) := by
  sorry

/-- The absorptive (real) component in the fast limit has unit half-width
in units of Δ²τ. -/
theorem kubo_fast_absorption {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Ioc (0 : ℝ) 1)
    (hlim : Tendsto b atTop (𝓝 0)) (ω : ℝ) :
    Tendsto (fun n => (kuboResponse (kuboFastPhase (b n)) ω).re) atTop
      (𝓝 (1 / (1 + ω ^ 2))) := by
  sorry

/-- Twice the absorptive component of the limiting slow response is the
two-sided Gaussian transform, in angular frequency units of Δ. -/
theorem kubo_gaussian_absorption (ω : ℝ) :
    (2 : ℂ) * ↑(kuboResponse (fun t => t ^ 2 / 2) ω).re =
      (2 * (Real.pi : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(ω : ℂ) ^ 2 / 2) := by
  sorry

end Coelestis.Spectroscopy
