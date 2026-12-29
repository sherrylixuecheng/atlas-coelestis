import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.InnerProductSpace.Basic
import CoelestisStatements.SoftMatter.FreelyJointedChain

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

* `freelyRotating_tangentCorrelation_limit`: the exponential correlation is derived as the
  continuum limit of PS-07's freely rotating chain: with bond length `b → 0⁺` and
  `b/(1 − c) → P > 0`, `c^⌊s/b⌋ → exp(−s/P)`.
* `freelyRotating_meanSq_formula_limit`, `freelyRotating_meanSq_continuum_limit`: PS-07.6's exact
  `⟨R²⟩` for `⌊L/b⌋` bonds obeying the freely rotating correlation law tends to `wlcMeanSq P L`.
* `wormLikeChain_of_freelyRotatingModel`: the same limit for PS-07's freely rotating chain model
  (fixed bond angle, uniform independent torsion), with no correlation law assumed.

Since `⟨R²⟩ / L²` depends on `L / P` only, the rod limit `P → ∞` is the same as `L / P → 0`.

**Not covered here.** A continuum random tangent field (measurability and the exchange of
expectation with the contour integrals; the discrete chains of `freelyRotating_meanSq_continuum_limit`
replace it), the derivation of the exponential
correlation from a bending energy `(κ/2)∫|t'|²` (`P = κ / k_B T` in three dimensions), the
Gaussian end-to-end distribution of the coil limit, the radius of gyration (Benoit–Doty),
force–extension (Marko–Siggia), and excluded volume.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SoftMatter/WormLikeChain.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PS-10
(propositions PS-10.1–PS-10.10).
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

/-! ## PS-10.7–PS-10.9 · The worm-like chain as the continuum limit of the freely rotating chain

Restores the derivation of the exponential tangent correlation. PS-07's freely rotating chain has
bond correlations `⟨rᵢ · rⱼ⟩ = b² c^|i−j|` (`c = cos θ`). Let the bond length `b → 0⁺` and
`c → 1` with `b/(1 − c) → P > 0` (fixed persistence length). Then the tangent correlation at
contour separation `s`, `c^⌊s/b⌋`, tends to `exp(−s/P)` (PS-10.7), and PS-07.6's exact `⟨R²⟩` for
`⌊L/b⌋` bonds tends to the Kratky–Porod value `wlcMeanSq P L` (PS-10.8 for the closed form,
PS-10.9 for chains of random bonds obeying the correlation law). The correlation law itself
remains a hypothesis, as in PS-07.6. Statements and proofs added by Claude Opus 5.5 medium,
2026-12-25.
-/

section ContinuumLimit

/-- **Tangent correlation of the worm-like chain from the freely rotating chain.** Take freely
rotating chains with bond length `b → 0⁺` and bond-angle cosine `c` such that
`b/(1 − c) → P > 0` (fixed persistence length). The tangent correlation `c^k` of PS-07
(`⟨rᵢ · rⱼ⟩ = b² c^|i−j|`), at the bond separation `k = ⌊s/b⌋` corresponding to contour
separation `s ≥ 0`, tends to `exp(−s/P)`. -/
theorem freelyRotating_tangentCorrelation_limit {ι : Type*} {l : Filter ι} {P s : ℝ}
    (hP : 0 < P) (hs : 0 ≤ s) (b c : ι → ℝ) (hbpos : ∀ᶠ n in l, 0 < b n)
    (hb : Tendsto b l (𝓝 0)) (hPlim : Tendsto (fun n => b n / (1 - c n)) l (𝓝 P)) :
    Tendsto (fun n => c n ^ ⌊s / b n⌋₊) l (𝓝 (exp (-s / P))) := by
  sorry

/-- **Kratky–Porod mean-square end-to-end distance as the continuum limit of the exact
freely rotating chain formula.** With `N = ⌊L/b⌋` bonds of length `b → 0⁺` (contour length
`L ≥ 0`) and `b/(1 − c) → P > 0`, PS-07's exact value
`N b² (1 + c)/(1 − c) − 2 b² c (1 − c^N)/(1 − c)²` tends to `wlcMeanSq P L`. -/
theorem freelyRotating_meanSq_formula_limit {ι : Type*} {l : Filter ι} {P L : ℝ}
    (hP : 0 < P) (hL : 0 ≤ L) (b c : ι → ℝ) (hbpos : ∀ᶠ n in l, 0 < b n)
    (hb : Tendsto b l (𝓝 0)) (hPlim : Tendsto (fun n => b n / (1 - c n)) l (𝓝 P)) :
    Tendsto (fun n => (⌊L / b n⌋₊ : ℝ) * b n ^ 2 * (1 + c n) / (1 - c n) -
        2 * b n ^ 2 * c n * (1 - c n ^ ⌊L / b n⌋₊) / (1 - c n) ^ 2) l
      (𝓝 (wlcMeanSq P L)) := by
  sorry

open MeasureTheory in
open scoped RealInnerProductSpace in
/-- **Worm-like chain as the continuum limit of freely rotating chains.** For each `n` let a
chain of `N = ⌊L/b⌋` bonds `rᵢ` (in any real inner product space, averages over a measure `μ`)
satisfy, eventually, the freely rotating correlation law `⟨rᵢ · rⱼ⟩ = b² c^|i−j|` of PS-07.
If the bond length `b → 0⁺` and `b/(1 − c) → P > 0`, then `⟨R²⟩ → 2 P L − 2 P² (1 − e^{−L/P})`,
the Kratky–Porod value `wlcMeanSq P L` (contour length `L ≥ 0`). -/
theorem freelyRotating_meanSq_continuum_limit {ι Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : Filter ι} {μ : Measure Ω} {P L : ℝ}
    (hP : 0 < P) (hL : 0 ≤ L) (b c : ι → ℝ) (hbpos : ∀ᶠ n in l, 0 < b n)
    (hb : Tendsto b l (𝓝 0)) (hPlim : Tendsto (fun n => b n / (1 - c n)) l (𝓝 P))
    (r : ∀ n, Fin ⌊L / b n⌋₊ → Ω → E)
    (hlaw : ∀ᶠ n in l, (∀ i j, Integrable (fun ω => ⟪r n i ω, r n j ω⟫) μ) ∧
      ∀ i j, ∫ ω, ⟪r n i ω, r n j ω⟫ ∂μ = b n ^ 2 * c n ^ Int.natAbs ((i : ℤ) - j)) :
    Tendsto (fun n => ∫ ω, ‖∑ i, r n i ω‖ ^ 2 ∂μ) l (𝓝 (wlcMeanSq P L)) := by
  sorry

end ContinuumLimit

/-! ## PS-10.10 · The worm-like chain from the freely rotating chain model

Composes PS-07.10 (the correlation law derived from fixed bond angle and free torsion) with
PS-10.9: no correlation law is assumed. Statement and proof added by Claude Opus 5.5 medium,
2026-12-25.
-/

open MeasureTheory in
open scoped RealInnerProductSpace in
/-- **Worm-like chain from the freely rotating chain model.** For each `n` let `r n` be a freely
rotating chain (PS-07.10 model: bond length `b n`, fixed bond angle `θ n`, torsion angles uniform
and independent of the past) on a probability space. If `b → 0⁺` and `b/(1 − cos θ) → P > 0`,
the mean-square end-to-end distance of the first `⌊L/b⌋` bonds tends to the Kratky–Porod value
`wlcMeanSq P L = 2 P L − 2 P² (1 − e^{−L/P})`. No correlation law is assumed. -/
theorem wormLikeChain_of_freelyRotatingModel {ι Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {l : Filter ι} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L) (b θ : ι → ℝ)
    (hbpos : ∀ᶠ n in l, 0 < b n) (hb : Tendsto b l (𝓝 0))
    (hPlim : Tendsto (fun n => b n / (1 - Real.cos (θ n))) l (𝓝 P))
    (F : ι → ℕ → MeasurableSpace Ω) (r u v : ι → ℕ → Ω → E) (φ : ι → ℕ → Ω → ℝ)
    (hmodel : ∀ᶠ n in l, IsFreelyRotatingChain μ (F n) (r n) (u n) (v n) (φ n) (b n) (θ n)) :
    Tendsto (fun n => ∫ ω, ‖∑ i ∈ Finset.range ⌊L / b n⌋₊, r n i ω‖ ^ 2 ∂μ) l
      (𝓝 (wlcMeanSq P L)) := by
  sorry

end Coelestis.SoftMatter
