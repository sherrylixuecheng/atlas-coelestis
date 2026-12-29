import CoelestisStatements.ParticlePhysics.FroissartPartialWaves

/-!
# PP-21 · Leading log-squared coefficient in the exponential-envelope model

At dimensionless squared energy `s ≥ exp 1`, assume nonnegative
partial waves bounded by one and by
`exp(N log s - ℓ/(sqrt s / κ))`, with `N ≥ 0` and `κ > 0`.
A ceiling cutoff gives reduced growth at most
`((N/κ) log s + 3 + 2/κ)^2`. Thus the leading coefficient is at most
`(N/κ)^2`. A unit profile below the floor cutoff satisfies the same
envelope and has the complementary bound with additive error one.
It demonstrates sharpness within the given numerical model. The
analytic origin of the envelope, crossing, and the physical
optical-theorem prefactor are separate.

The physical setting is Froissart, Phys. Rev. 123, 1053 (1961),
DOI 10.1103/PhysRev.123.1053.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.ParticlePhysics

/-- Weighted absorptive wave sum with the dimensionless energy normalization. -/
noncomputable def froissartReducedSum (s : ℝ) (a : ℕ → ℝ) : ℝ :=
  (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * a ℓ) / s

/-- The finite profile filling every wave below the threshold of the envelope. -/
noncomputable def froissartFilledCutoff (s N κ : ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ < ⌊Real.sqrt s / κ * N * Real.log s⌋₊ then 1 else 0

theorem froissart_reduced_leading_bound (a : ℕ → ℝ) {s N κ : ℝ}
    (hs : Real.exp 1 ≤ s) (hN : 0 ≤ N) (hκ : 0 < κ)
    (hNonneg : ∀ ℓ, 0 ≤ a ℓ) (hUnit : ∀ ℓ, a ℓ ≤ 1)
    (hEnvelope : ∀ ℓ : ℕ, a ℓ ≤ Real.exp (N * Real.log s - (ℓ : ℝ) / (Real.sqrt s / κ))) :
    froissartReducedSum s a ≤ (N / κ * Real.log s + 3 + 2 / κ) ^ 2 := by
  sorry

theorem froissart_filled_cutoff_bound {s N κ : ℝ}
    (hs : Real.exp 1 ≤ s) (hN : 0 ≤ N) (hκ : 0 < κ) :
    (∀ ℓ, 0 ≤ froissartFilledCutoff s N κ ℓ ∧ froissartFilledCutoff s N κ ℓ ≤ 1 ∧
      froissartFilledCutoff s N κ ℓ ≤ Real.exp (N * Real.log s - (ℓ : ℝ) / (Real.sqrt s / κ))) ∧
    (max 0 (N / κ * Real.log s - 1)) ^ 2 ≤ froissartReducedSum s (froissartFilledCutoff s N κ) := by
  sorry

/-- Every constant strictly above the modeled leading coefficient bounds
the logarithmically normalized wave sum at sufficiently high energy. -/
theorem froissart_eventual_log_normalized_upper (a : ℝ → ℕ → ℝ) {N κ ε : ℝ}
    (hN : 0 ≤ N) (hκ : 0 < κ) (hε : 0 < ε)
    (hWaves : ∀ s, Real.exp 1 ≤ s → ∀ ℓ,
      0 ≤ a s ℓ ∧ a s ℓ ≤ 1 ∧
        a s ℓ ≤ Real.exp (N * Real.log s - (ℓ : ℝ) / (Real.sqrt s / κ))) :
    ∀ᶠ s in atTop, froissartReducedSum s (a s) / Real.log s ^ 2 ≤ (N / κ + ε) ^ 2 := by
  sorry

end Coelestis.ParticlePhysics
