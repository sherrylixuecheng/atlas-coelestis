import CoelestisStatements.SoftMatter.SquareSAWRefinement

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# PS-04 · A necessary consequence of the square-lattice scaling conjecture

Theory: counts `c_n` of `n`-step self-avoiding walks on the square lattice and the conjectured form
`c_n ~ A μⁿ n^{11/32}`. The conjecture itself is not proved here.

Results. (1) Any sequence with `a_n/(μⁿ n^α) → A ≠ 0`, `μ ≠ 0`, has `a_{n+1}/a_n → μ`; so the
conjecture implies the ratio limit `c_{n+1}/c_n → μ`. (2) The ratio limit does not imply the scaling
form: `a_n = μⁿ` has the ratio limit and no positive amplitude at exponent `11/32`.

Proof idea: divide the normalized sequence by its shift and use `((n+1)/n)^α → 1`.
Catalogue id: PS-04. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology Conjectures.SquareLatticeSAW

namespace Coelestis.SoftMatter

/-- Power-law scaling with nonzero amplitude forces convergence of successive ratios. -/
theorem ratio_tendsto_of_scaling {a : ℕ → ℝ} {A μ α : ℝ} (hA : A ≠ 0) (hμ : μ ≠ 0)
    (hScaling : Tendsto (fun n : ℕ => a n / (μ ^ n * (n : ℝ) ^ α)) atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => a (n + 1) / a n) atTop (𝓝 μ) := by
  sorry

/-- The conjectured square-lattice scaling implies the ratio limit `c_{n+1}/c_n → μ`. -/
theorem sawCount_ratio_tendsto_of_scaling (hConjecture : NienhuisSquareLatticeScaling) :
    ∃ μ : ℝ, 1 < μ ∧
      Tendsto (fun n : ℕ => (sawCount (n + 1) : ℝ) / sawCount n) atTop (𝓝 μ) := by
  sorry

/-- The ratio limit alone does not give the scaling form with exponent `11/32`. -/
theorem ratio_limit_not_sufficient {μ : ℝ} (hμ : 1 < μ) :
    Tendsto (fun n : ℕ => μ ^ (n + 1) / μ ^ n) atTop (𝓝 μ) ∧
      ¬ ∃ A : ℝ, 0 < A ∧
        Tendsto (fun n : ℕ => μ ^ n / (μ ^ n * (n : ℝ) ^ ((11 : ℝ) / 32))) atTop (𝓝 A) := by
  sorry

end Coelestis.SoftMatter
