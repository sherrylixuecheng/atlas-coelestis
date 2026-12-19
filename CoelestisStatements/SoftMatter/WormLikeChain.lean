import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# PS-10 · Worm-like chain (Kratky–Porod): mean-square end-to-end distance (statement)

**Theory.** The worm-like chain of Kratky and Porod (1949) is a continuous, inextensible polymer of
contour length `L`, described by a unit tangent field `t(s)`, `0 ≤ s ≤ L`, whose orientational
memory decays exponentially along the contour with the persistence length `P`:

  `⟨t(s) · t(s')⟩ = exp(−|s − s'| / P)`.

The end-to-end vector is `R = ∫₀ᴸ t(s) ds`, so `‖R‖² = ∫₀ᴸ∫₀ᴸ t(s) · t(s') ds ds'`, and exchanging
the average with the two contour integrals gives

  `⟨R²⟩ = ∫₀ᴸ ∫₀ᴸ exp(−|s − s'| / P) ds' ds = 2 P L − 2 P² (1 − exp(−L / P))`.

The two classical limits: for `L ≪ P` the chain is a rigid rod, `⟨R²⟩ ≈ L²`; for `L ≫ P` it is a
random coil, `⟨R²⟩ ≈ 2 P L` (Kuhn length `2P`). This is the continuum analogue of the freely
rotating chain of PS-07 (`Coelestis.SoftMatter.freelyRotating_meanSq`), whose bond correlations
`b² c^|i−j|` become `exp(−|s − s'|/P)` in the limit of short bonds.

**Setting and version.** Continuum chain, persistence length `P > 0`, contour length `L ≥ 0`
(`L > 0` where a ratio by `L` is taken). The modelling step `⟨‖∫ t‖²⟩ = ∫∫ ⟨t · t⟩`
(exchange of expectation and integration) is *not* formalized: the theory is entered at the level
of the tangent correlation function. Concretely:

* `meanSq_of_tangentCorrelation`: any correlation function `corr s s'` that equals
  `exp(−|s − s'|/P)` on the square `[0, L]²` has double integral
  `∫₀ᴸ∫₀ᴸ corr = 2 P L − 2 P² (1 − exp(−L/P))` (Mathlib interval integrals).
* `wlcMeanSq P L` is defined as the Kratky–Porod double integral; `wlcMeanSq_eq` is its closed
  form.
* `wlcMeanSq_nonneg`, `wlcMeanSq_le_sq`: `0 ≤ ⟨R²⟩ ≤ L²` (the end-to-end distance never exceeds
  the contour length).
* `wlcMeanSq_rod_limit`: rod limit, `⟨R²⟩ / L² → 1` as `P → ∞` at fixed `L > 0`.
* `wlcMeanSq_coil_limit`: coil limit, `⟨R²⟩ / (2 P L) → 1` as `L → ∞` at fixed `P > 0`.

Since `⟨R²⟩ / L²` depends on `L / P` only, the rod limit `P → ∞` is the same as `L / P → 0`.

**Not covered here.** The probabilistic model itself (a random tangent field, measurability and
the exchange of expectation with the contour integrals), the derivation of the exponential
correlation from a bending energy `(κ/2)∫|t'|²` (`P = κ / k_B T` in three dimensions), the
Gaussian end-to-end distribution of the coil limit, the radius of gyration (Benoit–Doty),
force–extension (Marko–Siggia), and excluded volume.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SoftMatter/WormLikeChain.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PS-10
(propositions PS-10.1–PS-10.6).
-/

namespace Coelestis.SoftMatter

open Real Filter Topology

/-- The Kratky–Porod mean-square end-to-end distance of a worm-like chain of persistence length
`P` and contour length `L`: the double contour integral of the tangent correlation
`exp(−|s − s'|/P)` over `[0, L]²`. -/
noncomputable def wlcMeanSq (P L : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, ∫ s' in (0 : ℝ)..L, exp (-|s - s'| / P)

/-- **Kratky–Porod formula from the tangent correlation.** If the tangent correlation function
`corr s s' = ⟨t(s) · t(s')⟩` equals `exp(−|s − s'|/P)` on `[0, L]²` (persistence length `P > 0`,
contour length `L ≥ 0`), then its double integral, the mean-square end-to-end distance, is
`2 P L − 2 P² (1 − exp(−L/P))`. -/
theorem meanSq_of_tangentCorrelation {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L)
    (corr : ℝ → ℝ → ℝ)
    (hcorr : ∀ s ∈ Set.Icc 0 L, ∀ s' ∈ Set.Icc 0 L, corr s s' = exp (-|s - s'| / P)) :
    ∫ s in (0 : ℝ)..L, ∫ s' in (0 : ℝ)..L, corr s s' =
      2 * P * L - 2 * P ^ 2 * (1 - exp (-(L / P))) := by
  sorry

/-- **Worm-like chain, closed form.** `⟨R²⟩ = 2 P L − 2 P² (1 − exp(−L/P))` for `P > 0`, `L ≥ 0`. -/
theorem wlcMeanSq_eq {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L) :
    wlcMeanSq P L = 2 * P * L - 2 * P ^ 2 * (1 - exp (-(L / P))) := by
  sorry

/-- The mean-square end-to-end distance of a worm-like chain is nonnegative. -/
theorem wlcMeanSq_nonneg {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L) : 0 ≤ wlcMeanSq P L := by
  sorry

/-- The mean-square end-to-end distance never exceeds the square of the contour length:
`⟨R²⟩ ≤ L²`, with the rigid rod as the extreme case. -/
theorem wlcMeanSq_le_sq {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L) : wlcMeanSq P L ≤ L ^ 2 := by
  sorry

/-- **Rod limit.** At fixed contour length `L > 0`, `⟨R²⟩ / L² → 1` as the persistence length
`P → ∞` (equivalently `L / P → 0`): a stiff chain behaves as a rigid rod. -/
theorem wlcMeanSq_rod_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun P => wlcMeanSq P L / L ^ 2) atTop (𝓝 1) := by
  sorry

/-- **Coil limit.** At fixed persistence length `P > 0`, `⟨R²⟩ / (2 P L) → 1` as the contour
length `L → ∞`: a long chain is a random coil with Kuhn length `2 P`. -/
theorem wlcMeanSq_coil_limit {P : ℝ} (hP : 0 < P) :
    Tendsto (fun L => wlcMeanSq P L / (2 * P * L)) atTop (𝓝 1) := by
  sorry

end Coelestis.SoftMatter
