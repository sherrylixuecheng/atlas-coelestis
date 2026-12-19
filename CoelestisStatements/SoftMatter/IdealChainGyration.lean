import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat

/-!
# PS-107 · Radius of gyration of the ideal (freely jointed) chain (statement)

**Theory.** A chain of `N` bonds `r₀, …, r_{N-1}` joins `N + 1` beads at positions
`R_k = r₀ + ⋯ + r_{k-1}` (`k = 0, …, N`, `R₀ = 0`). Its squared radius of gyration is the mean
squared distance of the beads from their centre of mass,
`R_g² = (1/(N+1)) ∑_k |R_k − R_cm|²`, `R_cm = (1/(N+1)) ∑_k R_k`, and equals the pair form
`R_g² = (1/(N+1)²) ∑_{k<l} |R_k − R_l|²` (Lagrange's identity). For the ideal (freely jointed)
chain the bonds are uncorrelated with mean-square length `b²`, `⟨r_i · r_j⟩ = b² δ_ij`, so
`⟨|R_l − R_k|²⟩ = (l − k) b²` and
`⟨R_g²⟩ = b² N (N + 2) / (6 (N + 1))`.
Hence `⟨R_g²⟩/(N b²) → 1/6` and `⟨R²⟩/⟨R_g²⟩ → 6` as `N → ∞` (Debye's ideal-chain result
`R_g² = N b²/6`).

**Setting.** Bonds are random vectors `r i : Ω → E` in any real inner product space `E` on a
measurable space `Ω` with a measure `μ` (a probability measure in applications, not needed for the
algebra); averages are Bochner integrals. Bonds are indexed by `ℕ`; a chain of `N` bonds uses
`r 0, …, r (N-1)` and the hypotheses are imposed only on those. Beads are indexed by
`k ∈ Finset.range (N + 1)` and `chainBeadPosition x k = ∑_{i<k} x i`. The assumptions are the
second-moment hypotheses of the ideal chain, stated explicitly:
`hint` (the pair products `⟪r i, r j⟫` are integrable) and `hcorr` (`⟨⟪r i, r j⟫⟩ = b²` if
`i = j`, else `0`). Independence and isotropy are not assumed: any chain with these bond
correlations (e.g. the independent inversion-symmetric bonds of PS-07.4) qualifies. The limit
statements use an infinite bond sequence with the hypotheses for all `i, j` and `b ≠ 0`.

Statements:
* `gyrationRadiusSq_eq_pairSum`: for any `n ≥ 1` points, the centre-of-mass form equals the pair
  form `(1/n²) ∑_{k<l} ‖x_k − x_l‖²` (deterministic identity).
* `idealChain_meanSq_internal`: `⟨‖R_l − R_k‖²⟩ = (l − k) b²` for `k ≤ l ≤ N`.
* `idealChain_meanGyrationSq`: `⟨R_g²⟩ = b² N (N + 2)/(6 (N + 1))` exactly, for every `N`.
* `idealChain_gyration_limit`: `⟨R_g²⟩/(N b²) → 1/6`.
* `idealChain_endToEnd_div_gyration`: `⟨R²⟩/⟨R_g²⟩ → 6`, with `R = R_N` the end-to-end vector.

**Not covered here.** Correlated bonds (freely rotating chain, worm-like chain), excluded volume
(swollen chains), the Gaussian distribution of `R_g²` or of internal distances, the Debye
scattering function, branched or ring polymers, and the continuum Gaussian chain. The ratio of
the averages `⟨R²⟩/⟨R_g²⟩` is treated, not the average of the ratio.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/SoftMatter/IdealChainGyration.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id PS-107
(propositions PS-107.1–PS-107.5); it extends PS-07.
-/

namespace Coelestis.SoftMatter

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Position of bead `k` of a chain with bond vectors `x 0, x 1, …`:
`R_k = x 0 + ⋯ + x (k-1)`, with bead `0` at the origin. -/
noncomputable def chainBeadPosition (x : ℕ → E) (k : ℕ) : E := ∑ i ∈ Finset.range k, x i

/-- Centre of mass `(1/n) ∑_{k<n} x k` of the `n` equal-mass points `x 0, …, x (n-1)`. -/
noncomputable def beadCentreOfMass (n : ℕ) (x : ℕ → E) : E :=
  (n : ℝ)⁻¹ • ∑ k ∈ Finset.range n, x k

/-- Squared radius of gyration `R_g² = (1/n) ∑_{k<n} ‖x k − R_cm‖²` of `n` equal-mass points. -/
noncomputable def gyrationRadiusSq (n : ℕ) (x : ℕ → E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖x k - beadCentreOfMass n x‖ ^ 2

/-- **Radius of gyration as a pair sum (Lagrange's identity).** For `n ≥ 1` points,
`R_g² = (1/n²) ∑_{k<l<n} ‖x k − x l‖²`. -/
theorem gyrationRadiusSq_eq_pairSum {n : ℕ} (hn : 0 < n) (x : ℕ → E) :
    gyrationRadiusSq n x =
      ((n : ℝ) ^ 2)⁻¹ * ∑ l ∈ Finset.range n, ∑ k ∈ Finset.range l, ‖x k - x l‖ ^ 2 := by
  sorry

/-- **Mean-square internal distance of the ideal chain.** If the first `N` bonds have
correlations `⟨⟪r i, r j⟫⟩ = b² δ_ij`, then for beads `k ≤ l ≤ N`,
`⟨‖R_l − R_k‖²⟩ = (l − k) b²`. -/
theorem idealChain_meanSq_internal {μ : Measure Ω} {N k l : ℕ} (r : ℕ → Ω → E) (b : ℝ)
    (hint : ∀ i < N, ∀ j < N, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i < N, ∀ j < N, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0)
    (hkl : k ≤ l) (hlN : l ≤ N) :
    ∫ ω, ‖chainBeadPosition (fun i => r i ω) l - chainBeadPosition (fun i => r i ω) k‖ ^ 2 ∂μ =
      ((l : ℝ) - k) * b ^ 2 := by
  sorry

/-- **Mean-square radius of gyration of the ideal chain.** For a chain of `N` bonds with
correlations `⟨⟪r i, r j⟫⟩ = b² δ_ij` (`N + 1` beads),
`⟨R_g²⟩ = b² N (N + 2) / (6 (N + 1))`. -/
theorem idealChain_meanGyrationSq {μ : Measure Ω} {N : ℕ} (r : ℕ → Ω → E) (b : ℝ)
    (hint : ∀ i < N, ∀ j < N, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i < N, ∀ j < N, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    ∫ ω, gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => r i ω)) ∂μ =
      b ^ 2 * N * (N + 2) / (6 * (N + 1)) := by
  sorry

/-- **Long-chain limit `⟨R_g²⟩ ≈ N b²/6`.** For an infinite sequence of bonds with
`⟨⟪r i, r j⟫⟩ = b² δ_ij` and `b ≠ 0`, `⟨R_g²⟩/(N b²) → 1/6` as the number `N` of bonds grows. -/
theorem idealChain_gyration_limit {μ : Measure Ω} (r : ℕ → Ω → E) (b : ℝ) (hb : b ≠ 0)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    Tendsto (fun N : ℕ =>
        (∫ ω, gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => r i ω)) ∂μ) / (N * b ^ 2))
      atTop (𝓝 (1 / 6)) := by
  sorry

/-- **`⟨R²⟩ = 6 ⟨R_g²⟩` for long ideal chains.** Under the same hypotheses, the ratio of the
mean-square end-to-end distance `⟨‖R_N‖²⟩` to the mean-square radius of gyration tends to `6`. -/
theorem idealChain_endToEnd_div_gyration {μ : Measure Ω} (r : ℕ → Ω → E) (b : ℝ) (hb : b ≠ 0)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    Tendsto (fun N : ℕ =>
        (∫ ω, ‖chainBeadPosition (fun i => r i ω) N‖ ^ 2 ∂μ) /
          ∫ ω, gyrationRadiusSq (N + 1) (chainBeadPosition (fun i => r i ω)) ∂μ)
      atTop (𝓝 6) := by
  sorry

end Coelestis.SoftMatter
