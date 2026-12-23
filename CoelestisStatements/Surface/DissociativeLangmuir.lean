import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# SF-19 · Dissociative Langmuir isotherm

**Theory.** For dissociative adsorption `A₂(g) + 2 * ⇌ 2 A*` on ideal Langmuir sites, the
adsorption rate is proportional to the gas pressure and to the probability that two
neighbouring sites are free, `k_a P (1 - θ)²`, and the associative desorption rate to the
probability that two neighbouring sites are occupied, `k_d θ²`. At adsorption–desorption
equilibrium (equivalently, at steady state of `dθ/dt ∝ k_a P (1 - θ)² - k_d θ²`) the coverage is

`θ = √(K P) / (1 + √(K P))`, with `K = k_a / k_d`,

so that at low pressure the coverage grows as the square root of the pressure.

**Setting and assumptions.** Identical, independent sites with no lateral interactions; the
pair-site probabilities are the mean-field products `(1 - θ)²` and `θ²`; rate constants
`k_a > 0`, `k_d > 0` and pressure `P ≥ 0` are explicit hypotheses, as is `0 ≤ θ ≤ 1` for the
coverage.

**Version.** The balance `k_a P (1 - θ)² = k_d θ²` is the defining equilibrium condition; the
main result is that, among physical coverages, it holds exactly at the isotherm value. The
statistical-mechanical derivation of the pair probabilities is not part of this file.

**Proof sketch.** Writing `s = √(K P)`, the balance is `k_d ((s (1 - θ))² - θ²) = 0`; both
`s (1 - θ)` and `θ` are nonnegative, so this is `s (1 - θ) = θ`, i.e. `θ = s / (1 + s)`.

**Not covered.** Adsorption with dissociation into `n > 2` fragments, competitive dissociative
adsorption, lateral interactions and correlations between neighbouring sites, and kinetics
away from equilibrium.

Direction 23 (surface science and catalysis). Written by Claude Opus 5.5 medium.

This file is a statement only: the proofs are `sorry` and it is never part of the default
build. The proofs live in `Coelestis/Surface/DissociativeLangmuir.lean` under the same names.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Set

/-- Dissociative Langmuir coverage `√(K P) / (1 + √(K P))`. -/
noncomputable def dissociativeCoverage (K P : ℝ) : ℝ :=
  Real.sqrt (K * P) / (1 + Real.sqrt (K * P))

/-- Net adsorption rate `k_a P (1 - θ)² - k_d θ²` for `A₂ + 2 * ⇌ 2 A*`. -/
def dissociativeNetRate (ka kd P θ : ℝ) : ℝ :=
  ka * P * (1 - θ) ^ 2 - kd * θ ^ 2

/-- **Dissociative Langmuir isotherm.** For physical coverages `0 ≤ θ ≤ 1`, the net rate of
`A₂ + 2 * ⇌ 2 A*` vanishes exactly at `θ = √(K P) / (1 + √(K P))` with `K = k_a / k_d`. -/
theorem dissociative_balance_iff {ka kd P θ : ℝ} (hka : 0 < ka) (hkd : 0 < kd) (hP : 0 ≤ P)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    dissociativeNetRate ka kd P θ = 0 ↔ θ = dissociativeCoverage (ka / kd) P := by
  sorry

/-- The dissociative coverage lies in `[0, 1)`. -/
theorem dissociativeCoverage_mem_Ico (K P : ℝ) : dissociativeCoverage K P ∈ Ico 0 1 := by
  sorry

/-- The dissociative coverage increases strictly with pressure for `K > 0`. -/
theorem dissociativeCoverage_strictMonoOn {K : ℝ} (hK : 0 < K) :
    StrictMonoOn (dissociativeCoverage K) (Ici 0) := by
  sorry

end Coelestis.Surface
