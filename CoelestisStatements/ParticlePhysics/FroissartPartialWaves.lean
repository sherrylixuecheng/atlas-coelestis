import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Log-squared growth from partial-wave bounds (PP-39, toward PP-23)

The absorptive partial waves have weights `2ℓ+1`, a unit unitarity cap and a geometric tail.
Sum the low waves and the geometric tail separately. At dimensionless squared energy `s`,
assume the decay envelope `s^N exp(-ℓ/√s)` and normalize the weighted sum by `s`.
The cutoff `⌈√s N log s⌉` then yields a log-squared bound. Derivation of the wave envelope
from the scattering amplitude, the optical-theorem normalization, the sharp coefficient,
and the Pomeranchuk theorem are outside this model.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.ParticlePhysics

/-- A unit cap below the cutoff and geometric decay above it bound the weighted sum. -/
theorem partial_wave_cutoff_bound (a : ℕ → ℝ) (L : ℕ) {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hNonneg : ∀ ℓ, 0 ≤ a ℓ)
    (hUnitarity : ∀ ℓ, a ℓ ≤ 1) (hTail : ∀ j, a (j + L) ≤ q ^ j) :
    (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * a ℓ) ≤ ((L : ℝ) + 2 * (1 - q)⁻¹) ^ 2 := sorry

/-- A polynomially prefactored exponential envelope gives reduced log-squared growth. -/
theorem partial_wave_log_sq (a : ℕ → ℝ) {s : ℝ} (N : ℕ)
    (hs : Real.exp 1 ≤ s) (hNonneg : ∀ ℓ, 0 ≤ a ℓ) (hUnitarity : ∀ ℓ, a ℓ ≤ 1)
    (hEnvelope : ∀ ℓ : ℕ, a ℓ ≤ s ^ N * Real.exp (-(ℓ : ℝ) / Real.sqrt s)) :
    (∑' ℓ : ℕ, (2 * (ℓ : ℝ) + 1) * a ℓ) / s ≤ ((N : ℝ) + 5) ^ 2 * Real.log s ^ 2 := sorry

end Coelestis.ParticlePhysics
