import CoelestisStatements.ContinuumMechanics.RayleighBenardSineProjection
import CoelestisStatements.ContinuumMechanics.RayleighBenardSineModes

/-!
# FL-20 · Stationary free-free onset for general vertical profiles

A continuous Dirichlet profile with zero sine coefficients has a
continuous odd extension on the circle of period two. Its complex
Fourier coefficients vanish, so the profile vanishes. For general
smooth stationary separated vertical profiles, applying the existing
projection identity to velocity, its vertical Helmholtz operator,
and temperature gives a nontrivial modal amplitude equation. The
neutral minimum follows, and the fundamental sine realizes it.
Horizontal separation and the time-dependent PDE are inputs or separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set MeasureTheory intervalIntegral

/-- Continuous Dirichlet profiles with vanishing sine coefficients vanish on the layer. -/
theorem rayleigh_sine_complete (u : ℝ → ℝ) (hu : Continuous u) (h₀ : u 0 = 0)
    (h₁ : u 1 = 0) (hc : ∀ n : ℕ, rayleighSineCoefficient n u = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x = 0 := by
  sorry

/-- Any nonzero stationary smooth vertical profile forces the neutral curve
for at least one positive vertical mode. -/
theorem rayleigh_benard_stationary_vertical_mode
    (k Ra : ℝ) (hk : 0 < k) (w θ : ℝ → ℝ)
    (hw : ContDiff ℝ 2 w) (hθ : ContDiff ℝ 2 θ)
    (hLw : ContDiff ℝ 2 (rayleighBenardVertical k w))
    (hw₀ : w 0 = 0) (hw₁ : w 1 = 0)
    (hLw₀ : rayleighBenardVertical k w 0 = 0)
    (hLw₁ : rayleighBenardVertical k w 1 = 0)
    (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = 0)
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, w x ≠ 0)
    (hEq : ∀ z, rayleighBenardVertical k (rayleighBenardVertical k w) z =
      Ra * k ^ 2 * θ z ∧ -rayleighBenardVertical k θ z = w z) :
    ∃ n : ℕ, 1 ≤ n ∧ Ra = (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 := by
  sorry

end Coelestis.ContinuumMechanics
