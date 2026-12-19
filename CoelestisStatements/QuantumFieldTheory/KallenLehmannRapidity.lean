import Mathlib

/-!
# QF-20 · Massive shell factorization from boost invariance in 1+1 dimensions

On the open forward timelike cone use the logarithms of the positive light
cone coordinates. Their sum is log invariant mass squared and half their
difference is rapidity. Boosts translate only rapidity. Haar uniqueness
on each mass-window marginal then gives the product of the mass measure
and Lebesgue rapidity measure. Assume finite mass over each compact
rapidity window, uniformly over the mass axis. This covers the supplied
positive spectral measure on the massive cone. It leaves massless rays
and construction of the measure from the field outside the result.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.QuantumFieldTheory

/-- Log invariant mass squared and rapidity from log light-cone coordinates. -/
noncomputable def klLogMassRapidity (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 + z.2, (z.1 - z.2) / 2)

/-- Inverse of the log mass and rapidity coordinates. -/
noncomputable def klLogLightCone (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / 2 + z.2, z.1 / 2 - z.2)

/-- A boost of rapidity `t` in log light-cone coordinates. -/
noncomputable def klLogBoost (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + t, z.2 - t)

/-- The positive-energy momentum associated to log light-cone coordinates. -/
noncomputable def klTimelikeMomentum (z : ℝ × ℝ) : ℝ × ℝ :=
  ((Real.exp z.1 + Real.exp z.2) / 2, (Real.exp z.1 - Real.exp z.2) / 2)

/-- Rapidity is translated and invariant mass squared is unchanged. -/
theorem kl_log_boost_coordinates (t : ℝ) (z : ℝ × ℝ) :
    klLogMassRapidity (klLogBoost t z) =
      ((klLogMassRapidity z).1, t + (klLogMassRapidity z).2) := by
  sorry

/-- The sum of the log light-cone coordinates is the logarithm of the
physical mass square. -/
theorem kl_timelike_mass_square (z : ℝ × ℝ) :
    (klTimelikeMomentum z).1 ^ 2 - (klTimelikeMomentum z).2 ^ 2 =
      Real.exp (klLogMassRapidity z).1 := by
  sorry

/-- Boost invariance forces factorization, with the mass-window measure
uniquely determined by the rapidity interval `[0,1]`. -/
theorem kl_massive_rapidity_factorization (μ : Measure (ℝ × ℝ))
    (hboost : ∀ t, μ.map (klLogBoost t) = μ)
    (hfinite : ∀ K : Set ℝ, IsCompact K →
      μ.map klLogMassRapidity (univ ×ˢ K) < ∞) :
    ∃! ρ : Measure ℝ, μ.map klLogMassRapidity = ρ.prod volume := by
  sorry

/-- Push the factorized measure back to the physical energy and momentum.
The energy-momentum map uses the positive massive shell at each log mass. -/
theorem kl_massive_momentum_factorization (μ : Measure (ℝ × ℝ))
    (hboost : ∀ t, μ.map (klLogBoost t) = μ)
    (hfinite : ∀ K : Set ℝ, IsCompact K →
      μ.map klLogMassRapidity (univ ×ˢ K) < ∞) :
    ∃! ρ : Measure ℝ, μ.map klLogMassRapidity = ρ.prod volume ∧
      μ.map klTimelikeMomentum = (ρ.prod volume).map (klTimelikeMomentum ∘ klLogLightCone) := by
  sorry

end Coelestis.QuantumFieldTheory
