import CoelestisStatements.ContinuumMechanics.RayleighBenardInitialValue
import PDE.Analysis.Fourier.SineSeries.IntervalL2

/-!
# FL-20 · Vertical (L²) reconstruction for the linear initial-value problem

Each horizontal wavenumber evolves its vertical sine coefficients by the
two-component Boussinesq system. For square-integrable initial profiles the
coupled sine series converge in (L²) on the circle of length two, using odd
reflection across the plates. The evolution is norm continuous at time zero,
where the sums equal the odd extensions of the prescribed data.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped NNReal ENNReal

namespace Coelestis.ContinuumMechanics

/-- The separated evolution with arbitrary (L²) vertical data, reconstructed by strongly
convergent sine series with the amplitudes of the linear Boussinesq equations. -/
theorem rayleigh_benard_vertical_l2_reconstruction (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (w₀ θ₀ : ℝ → ℝ)
    (hw₀ : MemLp w₀ 2 (volume.restrict (Ioc 0 1)))
    (hθ₀ : MemLp θ₀ 2 (volume.restrict (Ioc 0 1))) :
    ∃ (W T : ℕ → ℝ → ℝ) (w θ : ℝ≥0 → Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))),
      (∀ n, W n 0 = intervalCoefficient w₀ n ∧ T n 0 = intervalCoefficient θ₀ n) ∧
      (∀ (n : ℕ) (t : ℝ),
        let q := k ^ 2 + ((n.succ : ℝ) * Real.pi) ^ 2
        HasDerivAt (W n) (-(Pr * q) * W n t + (Pr * Ra * k ^ 2 / q) * T n t) t ∧
        HasDerivAt (T n) (W n t - q * T n t) t) ∧
      Continuous w ∧ Continuous θ ∧
      w 0 = oddIntervalL2 w₀ hw₀ ∧ θ 0 = oddIntervalL2 θ₀ hθ₀ ∧
      ∀ t : ℝ≥0,
        HasSum (fun n => (W n t : ℂ) • sineL2Mode n) (w t) ∧
        HasSum (fun n => (T n t : ℂ) • sineL2Mode n) (θ t) := by
  sorry

/-- Positive-time strips have uniform summable bounds for every polynomially weighted
vertical coefficient. This supplies bounds for any order of spatial differentiation. -/
theorem rayleigh_benard_vertical_strip_majorant (k Pr Ra : ℝ) (hPr : 0 < Pr)
    (W T : ℕ → ℝ → ℝ) (hW : ∀ n, Continuous (W n)) (hT : ∀ n, Continuous (T n))
    (hODE : ∀ (n : ℕ) (t : ℝ), 0 < t →
      let q := k ^ 2 + ((n.succ : ℝ) * Real.pi) ^ 2
      HasDerivAt (W n) (-(Pr * q) * W n t + (Pr * Ra * k ^ 2 / q) * T n t) t ∧
      HasDerivAt (T n) (W n t - q * T n t) t)
    (M : ℝ) (hM : 0 ≤ M) (hInit : ∀ n, |W n 0| ≤ M ∧ |T n 0| ≤ M)
    (τ R : ℝ) (hτ : 0 < τ) (j : ℕ) :
    ∃ b : ℕ → ℝ, Summable b ∧ ∀ (n : ℕ) (t : ℝ), t ∈ Icc τ R →
      ((n.succ : ℝ) * Real.pi) ^ j * |W n t| ≤ b n ∧
      ((n.succ : ℝ) * Real.pi) ^ j * |T n t| ≤ b n := by
  sorry

end Coelestis.ContinuumMechanics
