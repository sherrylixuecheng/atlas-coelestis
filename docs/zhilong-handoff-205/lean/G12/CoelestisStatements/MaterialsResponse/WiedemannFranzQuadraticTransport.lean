import OMAISommerfeldTransport

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# MR-08 · The Sommerfeld Lorenz number fails for `Σ(E) = E²` at `μ = 0`

Theory: kinetic integrals `K_k = ∫ Σ(E) (E - μ)^k (-∂f/∂E) dE` with the Fermi window of
`OMAISommerfeldTransport`.

Result: for the transport distribution `Σ(E) = E²` with `μ = 0`, which is smooth, nonnegative and of
polynomial growth but vanishes at `μ`, one has `K₁ = 0` and
`K₂ K₀⁻¹ > (π²/3) (k_B T)²` at every `T > 0`. Hence `κ/(σT)` is strictly above the Sommerfeld value
at every temperature and the low-temperature limit cannot hold without `Σ(μ) > 0`.

Proof idea: `K₀ = (k_B T)² M₂`, `K₂ = (k_B T)⁴ M₄` with window moments `M₂ = π²/3`, `M₀ = 1`, and
`M₄ - M₂² = ∫ (x² - π²/3)² w dx > 0`. The exact value `M₄ = 7π⁴/15` is not needed.
Integrability uses `x⁴ w(x) ≤ 744/(1 + x²)`.
Catalogue id: MR-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open MeasureTheory OMAI.PhyslibBridge.Sommerfeld

namespace Coelestis.MaterialsResponse

/-- The fourth moment of the Fermi window is finite. -/
theorem integrable_fourth_mul_fermiWindow :
    Integrable (fun x : ℝ => x ^ 4 * fermiWindow x) := by
  sorry

/-- The window has variance: `(π²/3)² < ∫ x⁴ w(x) dx`. -/
theorem sq_second_moment_lt_fourth_moment :
    (Real.pi ^ 2 / 3) ^ 2 < ∫ x : ℝ, x ^ 4 * fermiWindow x := by
  sorry

/-- Kinetic integral of the quadratic transport distribution `Σ(E) = E²` at `μ = 0`. -/
noncomputable def quadraticKineticIntegral (kT : ℝ) (k : ℕ) : ℝ :=
  ∫ E : ℝ, E ^ 2 * E ^ k * (fermiWindow (E / kT) / kT)

/-- Scaling: `K_k = (k_B T)^{k+2} ∫ x^{k+2} w(x) dx`. -/
theorem quadraticKineticIntegral_eq {kT : ℝ} (hkT : 0 < kT) (k : ℕ) :
    quadraticKineticIntegral kT k = kT ^ (k + 2) * ∫ x : ℝ, x ^ (k + 2) * fermiWindow x := by
  sorry

/-- **Counterexample.** For `Σ(E) = E²`, `μ = 0`: `K₀ > 0`, `K₁ = 0` and
`K₂/K₀ > (π²/3)(k_B T)²` at every temperature. -/
theorem quadraticTransport_lorenz_gt {kT : ℝ} (hkT : 0 < kT) :
    0 < quadraticKineticIntegral kT 0 ∧ quadraticKineticIntegral kT 1 = 0 ∧
      Real.pi ^ 2 / 3 * kT ^ 2 <
        (quadraticKineticIntegral kT 2 -
          quadraticKineticIntegral kT 1 ^ 2 / quadraticKineticIntegral kT 0) /
            quadraticKineticIntegral kT 0 := by
  sorry

end Coelestis.MaterialsResponse
