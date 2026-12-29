import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# FL-20 · Normalized sine and cosine coefficient embeddings

The coefficients of the normalized positive sine modes map isometrically
to the odd integer Fourier sequences. Each positive frequency contributes
at two signed indices, with factors −i/√2 and i/√2. The cosine map has
factor 1/√2 at each signed nonzero index and preserves the even constant
mode. Both ranges are exact, by recovering the positive-side coefficients.
-/

set_option autoImplicit false
open scoped lp ENNReal

namespace Coelestis.ContinuumMechanics

local notation "N₂" => ℓ²(ℕ, ℂ)
local notation "Z₂" => ℓ²(ℤ, ℂ)
local notation "ρ" => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

/-- The normalized sine coefficients identify ℓ² of positive vertical modes
with all odd integer Fourier coefficients. Index n represents frequency n+1. -/
theorem rayleigh_vertical_sine_coefficient_isometry :
    ∃ E : N₂ →ₗᵢ[ℂ] Z₂,
      (∀ f, E f 0 = 0 ∧ ∀ n : ℕ,
        E f ((n : ℤ) + 1) = (-Complex.I * ρ) * f n ∧
        E f (-((n : ℤ) + 1)) = (Complex.I * ρ) * f n) ∧
      Set.range E = {g | ∀ j : ℤ, g (-j) = -g j} := by
  sorry

/-- The normalized cosine coefficients identify ℓ² indexed from zero with all
even integer Fourier coefficients. The constant coefficient is unchanged. -/
theorem rayleigh_vertical_cosine_coefficient_isometry :
    ∃ E : N₂ →ₗᵢ[ℂ] Z₂,
      (∀ f, E f 0 = f 0 ∧ ∀ n : ℕ,
        E f ((n : ℤ) + 1) = ρ * f (n + 1) ∧
        E f (-((n : ℤ) + 1)) = ρ * f (n + 1)) ∧
      Set.range E = {g | ∀ j : ℤ, g (-j) = g j} := by
  sorry

end Coelestis.ContinuumMechanics
