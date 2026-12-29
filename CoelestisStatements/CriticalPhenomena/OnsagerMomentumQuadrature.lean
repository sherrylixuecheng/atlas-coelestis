import CoelestisStatements.CriticalPhenomena.OnsagerIsingLimit
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# CP-35 · Uniform midpoint error for the Onsager dispersion

Write the dispersion as twice arsinh of the Euclidean norm of a constant
mass coordinate and sin(πt). The norm and arsinh are 1-Lipschitz, and the
sin term is π-Lipschitz. This avoids differentiating arcosh at its endpoint
and gives a 2π bound even at critical coupling. A uniform midpoint sum
then approximates the dispersion integral with error at most π/N.

The transfer spectrum is supplied, as in the conditional pressure limit.
Its per-site pressure inherits half the dispersion quadrature error.
Catalogue id: CP-35. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Set MeasureTheory

/-- The dispersion is uniformly Lipschitz in momentum, including at the critical coupling. -/
theorem onsager_dispersion_momentum_lipschitz {K : ℝ} (hK : 0 < K) (t u : ℝ) :
    |onsagerDispersion K t - onsagerDispersion K u| ≤
      2 * Real.pi * |t - u| := by
  sorry

/-- Conditional on the input transfer spectrum, the finite-width pressure has explicit quadrature error. -/
theorem onsager_pressure_midpoint_error (K : ℝ) (hK : 0 < K)
    (leading : ℕ → ℝ)
    (hSpectrum : ∀ n : ℕ,
      Real.log (leading n) =
        ((n : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1),
            onsagerDispersion K (((j : ℝ) + 1 / 2) / ((n : ℝ) + 1))) (n : ℕ) :
    |Real.log (leading n) / ((n : ℝ) + 1) -
      (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))| ≤
      Real.pi / (2 * ((n : ℝ) + 1)) := by
  sorry

end Coelestis.CriticalPhenomena
