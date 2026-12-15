import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# NR-07 · Poisson counting statistics of radioactive decay (statement)

A source holds `N₀` radioactive nuclei of one kind, with decay constant `λ > 0`. Each nucleus
decays at a random time `Tᵢ`, the lifetimes are independent, and each has the exponential law
`P(Tᵢ ≤ t) = 1 − e^{−λt}` for `t ≥ 0` (the probabilistic form of the exponential decay law NP-01:
the expected surviving fraction is `e^{−λt}`). The number of nuclei that decay within the counting
time `t` is `X = #{i | Tᵢ ≤ t}` (`decayCount`).

Results stated here:

* **single nucleus:** a nucleus with exponential lifetime decays within `t ≥ 0` with probability
  `p = 1 − e^{−λt}` (`decayProb`);
* **binomial count:** `X` has the binomial law `Bin(N₀, p)`;
* **Poisson limit:** if `N₀ → ∞` while `N₀ p → μ` (for example `N₀ p = μ` fixed: many nuclei and
  a counting time short compared with the half-life), the binomial probabilities of each count `k`
  tend to the Poisson probabilities `e^{−μ} μ^k / k!`; this is stated both for a general sequence
  of probabilities `p_{N₀}` and for `p_{N₀} = 1 − e^{−λ_{N₀} t}`;
* **variance equals mean:** the Poisson law `Po(μ)` has mean `μ` and variance `μ`;
* **thinning:** if a Poisson(`μ`) number of decays occur and each is detected independently with a
  fixed efficiency `ε`, so that given `n` decays the detected number is `Bin(n, ε)`, the detected
  count is Poisson(`ε μ`). In Lean this is the compound (mixture) law
  `Po(μ).bind (n ↦ Bin(n, ε)) = Po(ε μ)` (Giry-monad `bind`).

Mathlib definitions are used throughout: `ProbabilityTheory.expMeasure` (exponential law),
`iIndepFun` (independence), `ProbabilityTheory.binomial` (`Bin(n, p)`),
`ProbabilityTheory.poissonMeasure` (`Po(μ)`), `ProbabilityTheory.variance`; the Poisson limit
reuses Mathlib's `tendsto_choose_mul_pow_of_tendsto_mul_atTop`. Probabilities are elements of the
unit interval `I = [0, 1]`; the Poisson mean `μ` is a nonnegative real (`ℝ≥0`). Lifetimes are
assumed measurable, and the probability space is assumed to be a probability space.

Proof sketch: the event `X = k` is the disjoint union, over the `k`-element sets `s` of nuclei,
of "exactly the nuclei of `s` have decayed"; independence factors each such probability into
`p^k (1 − p)^{N₀−k}`, and there are `C(N₀, k)` sets `s`. The Poisson moments and the thinning
identity are exponential-series computations: `Σ_m (μ(1−ε))^m / m! = e^{μ(1−ε)}`.

Not covered: dead-time corrections, background subtraction, decay chains and several nuclides,
the time-ordering of counts (the Poisson process and its exponential waiting times), convergence
in total variation (only convergence of each point probability is stated), and detection
efficiency that varies between decays. Catalogue id NR-07.
-/

namespace Coelestis.Nuclear

open MeasureTheory ProbabilityTheory Filter Topology unitInterval
open scoped NNReal ENNReal

/-- Probability `1 − e^{−λt}` that a nucleus with decay constant `λ` decays within the time `t`,
as an element of the unit interval (clamped into `[0, 1]`; for `λ t ≥ 0` no clamping occurs, see
`decayProb_coe`). -/
noncomputable def decayProb (lam t : ℝ) : I :=
  Set.projIcc 0 1 zero_le_one (1 - Real.exp (-(lam * t)))

/-- Number of the `N₀` nuclei whose decay time `T i ω` is at most `t`. -/
noncomputable def decayCount {Ω : Type*} {N₀ : ℕ} (T : Fin N₀ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  (Finset.univ.filter fun i => T i ω ≤ t).card

/-- For `λ t ≥ 0`, `decayProb λ t` is `1 − e^{−λt}`. -/
theorem decayProb_coe {lam t : ℝ} (hlt : 0 ≤ lam * t) :
    (decayProb lam t : ℝ) = 1 - Real.exp (-(lam * t)) := by
  sorry

/-- **Single nucleus (NP-01, probabilistic form).** A nucleus whose lifetime `τ` has the
exponential law with decay constant `λ > 0` decays within the time `t ≥ 0` with probability
`1 − e^{−λt}`. -/
theorem measureReal_decay_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ}
    (hlam : 0 < lam) {τ : Ω → ℝ} (hτ : HasLaw τ (expMeasure lam) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | τ ω ≤ t} = 1 - Real.exp (-(lam * t)) := by
  sorry

/-- **Binomial counting statistics.** `N₀` nuclei with independent, measurable lifetimes, each with
the exponential law of decay constant `λ > 0`: the number of nuclei decayed by the time `t` has
the binomial law `Bin(N₀, p)` with `p = decayProb λ t` (`= 1 − e^{−λt}` for `t ≥ 0`). -/
theorem hasLaw_decayCount_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N₀ : ℕ} {lam : ℝ} (hlam : 0 < lam) {T : Fin N₀ → Ω → ℝ}
    (hMeas : ∀ i, Measurable (T i)) (hIndep : iIndepFun T P)
    (hExp : ∀ i, HasLaw (T i) (expMeasure lam) P) (t : ℝ) :
    HasLaw (decayCount T t) (binomial N₀ (decayProb lam t)) P := by
  sorry

/-- **Poisson limit of the binomial law.** If `n p_n → μ` as `n → ∞`, then for every count `k`
the binomial probability `Bin(n, p_n){k}` tends to the Poisson probability `Po(μ){k}`. -/
theorem tendsto_binomial_poissonMeasure {p : ℕ → I} {μ : ℝ≥0}
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 (μ : ℝ))) (k : ℕ) :
    Tendsto (fun n : ℕ => (binomial n (p n)).real {k}) atTop
      (𝓝 ((poissonMeasure μ).real {k})) := by
  sorry

/-- **Poisson limit of radioactive counting.** For `n` nuclei with decay constant `λ_n ≥ 0`
counted for the time `t ≥ 0`, if the expected count `n (1 − e^{−λ_n t})` tends to `μ`, then the
probability `Bin(n, 1 − e^{−λ_n t}){k}` of `k` counts tends to `e^{−μ} μ^k / k!`. -/
theorem tendsto_decayCount_poisson {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) {t : ℝ} (ht : 0 ≤ t)
    {μ : ℝ≥0}
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * (1 - Real.exp (-(lam n * t)))) atTop (𝓝 (μ : ℝ)))
    (k : ℕ) :
    Tendsto (fun n : ℕ => (binomial n (decayProb (lam n) t)).real {k}) atTop
      (𝓝 (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ k / k.factorial)) := by
  sorry

/-- **Poisson mean.** The mean of `Po(μ)` is `μ`. -/
theorem integral_poissonMeasure_natCast (μ : ℝ≥0) :
    ∫ n, (n : ℝ) ∂(poissonMeasure μ) = μ := by
  sorry

/-- **Poisson variance equals the mean.** The variance of `Po(μ)` is `μ`. -/
theorem variance_poissonMeasure (μ : ℝ≥0) :
    variance (fun n : ℕ => (n : ℝ)) (poissonMeasure μ) = μ := by
  sorry

/-- **Thinning by a detector of fixed efficiency.** A Poisson(`μ`) number of decays, each detected
independently with probability `ε` (given `n` decays, `Bin(n, ε)` detections), gives a
Poisson(`ε μ`) number of detections. -/
theorem poissonMeasure_bind_binomial (μ : ℝ≥0) (ε : I) :
    (poissonMeasure μ).bind (fun n => binomial n ε) = poissonMeasure (toNNReal ε * μ) := by
  sorry

end Coelestis.Nuclear
