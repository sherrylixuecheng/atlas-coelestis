import Mathlib.Probability.Distributions.Binomial
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# NR-07 · Poisson counting statistics of radioactive decay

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
  unfold decayProb
  rw [Set.projIcc_of_mem]
  constructor
  · have : Real.exp (-(lam * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  · have := Real.exp_pos (-(lam * t)); linarith

/-- For `λ > 0`, `decayProb λ t` is the exponential distribution function at `t` (Mathlib's
`cdf_expMeasure_eq`); for `t < 0` both are `0`. -/
private theorem decayProb_eq_cdf {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (decayProb lam t : ℝ) = cdf (expMeasure lam) t := by
  rw [cdf_expMeasure_eq hlam]
  split_ifs with ht
  · exact decayProb_coe (mul_nonneg hlam.le ht)
  · unfold decayProb
    have : 1 < Real.exp (-(lam * t)) := Real.one_lt_exp_iff.mpr (by nlinarith)
    rw [Set.projIcc_of_le_left _ (by linarith)]

/-- **Single nucleus (NP-01, probabilistic form).** A nucleus whose lifetime `τ` has the
exponential law with decay constant `λ > 0` decays within the time `t ≥ 0` with probability
`1 − e^{−λt}`. -/
theorem measureReal_decay_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {lam : ℝ}
    (hlam : 0 < lam) {τ : Ω → ℝ} (hτ : HasLaw τ (expMeasure lam) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | τ ω ≤ t} = 1 - Real.exp (-(lam * t)) := by
  have := isProbabilityMeasure_expMeasure hlam
  rw [hτ.measureReal_eq (p := fun x => x ≤ t) measurableSet_Iic, ← decayProb_coe (mul_nonneg hlam.le ht),
    decayProb_eq_cdf hlam, ProbabilityTheory.cdf_eq_real]
  rfl

/-- **Binomial counting statistics.** `N₀` nuclei with independent, measurable lifetimes, each with
the exponential law of decay constant `λ > 0`: the number of nuclei decayed by the time `t` has
the binomial law `Bin(N₀, p)` with `p = decayProb λ t` (`= 1 − e^{−λt}` for `t ≥ 0`). -/
theorem hasLaw_decayCount_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N₀ : ℕ} {lam : ℝ} (hlam : 0 < lam) {T : Fin N₀ → Ω → ℝ}
    (hMeas : ∀ i, Measurable (T i)) (hIndep : iIndepFun T P)
    (hExp : ∀ i, HasLaw (T i) (expMeasure lam) P) (t : ℝ) :
    HasLaw (decayCount T t) (binomial N₀ (decayProb lam t)) P := by
  have := isProbabilityMeasure_expMeasure hlam
  set p := decayProb lam t with hp
  have hcount : Measurable (decayCount T t) := by
    have : decayCount T t = fun ω => ∑ i, (Set.Iic t).indicator (fun _ => (1 : ℕ)) (T i ω) := by
      funext ω
      rw [decayCount, Finset.card_filter]
      simp [Set.indicator_apply]
    rw [this]
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator measurableSet_Iic).comp (hMeas i)
  -- probability that one nucleus has decayed / survived
  have hle : ∀ i, P (T i ⁻¹' Set.Iic t) = ENNReal.ofReal p := by
    intro i
    rw [← Measure.map_apply (hMeas i) measurableSet_Iic, (hExp i).map_eq, hp, decayProb_eq_cdf hlam,
      ProbabilityTheory.cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hgt : ∀ i, P (T i ⁻¹' Set.Ioi t) = ENNReal.ofReal (1 - p) := by
    intro i
    rw [← Set.compl_Iic, Set.preimage_compl, prob_compl_eq_one_sub (measurableSet_Iic.preimage (hMeas i)),
      hle, ENNReal.ofReal_sub _ p.2.1, ENNReal.ofReal_one]
  refine ⟨hcount.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.map_apply hcount (measurableSet_singleton k), binomial_singleton]
  classical
  let A : Finset (Fin N₀) → Set Ω := fun s =>
    ⋂ i ∈ (Finset.univ : Finset (Fin N₀)), T i ⁻¹' (if i ∈ s then Set.Iic t else Set.Ioi t)
  have hA : ∀ s ω, ω ∈ A s ↔ (Finset.univ.filter fun i => T i ω ≤ t) = s := by
    intro s ω
    simp only [A, Set.mem_iInter, Set.mem_preimage, Finset.mem_univ, true_implies]
    constructor
    · intro h
      ext i
      have := h i
      split_ifs at this with hi
      · simpa [hi] using this
      · simpa [hi] using this
    · intro h i
      split_ifs with hi
      · rw [← h] at hi; simpa using hi
      · rw [← h] at hi; simpa using hi
  have hset : decayCount T t ⁻¹' {k} = ⋃ s ∈ Finset.univ.powersetCard k, A s := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, exists_prop, hA]
    constructor
    · intro h; exact ⟨_, h, rfl⟩
    · rintro ⟨s, hs, rfl⟩; exact hs
  have hAmeas : ∀ s, MeasurableSet (A s) := fun s =>
    Finset.measurableSet_biInter _ fun i _ => by
      split_ifs
      · exact measurableSet_Iic.preimage (hMeas i)
      · exact measurableSet_Ioi.preimage (hMeas i)
  have hAprob : ∀ s : Finset (Fin N₀), P (A s) = ENNReal.ofReal p ^ s.card *
      ENNReal.ofReal (1 - p) ^ (N₀ - s.card) := by
    intro s
    rw [hIndep.measure_inter_preimage_eq_mul _ (fun i _ => by
      split_ifs
      · exact measurableSet_Iic
      · exact measurableSet_Ioi)]
    have hfac : ∀ i, P (T i ⁻¹' if i ∈ s then Set.Iic t else Set.Ioi t) =
        if i ∈ s then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
      intro i
      split_ifs
      · exact hle i
      · exact hgt i
    rw [Finset.prod_congr rfl (fun i _ => hfac i), Finset.prod_ite]
    simp only [Finset.prod_const]
    congr 2
    · simp
    · rw [Finset.filter_not, Finset.card_sdiff]
      simp
  rw [hset, measure_biUnion_finset _ (fun s _ => hAmeas s)]
  · rw [Finset.sum_congr rfl (fun s hs => by rw [hAprob, (Finset.mem_powersetCard.mp hs).2]),
      Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_pow p.2.1, ENNReal.ofReal_pow (by linarith [p.2.2]), ENNReal.ofReal_natCast,
      mul_assoc]
  · intro s _ s' _ hss'
    refine Set.disjoint_left.mpr fun ω h1 h2 => hss' ?_
    rw [← (hA s ω).mp h1, (hA s' ω).mp h2]

/-- **Poisson limit of the binomial law.** If `n p_n → μ` as `n → ∞`, then for every count `k`
the binomial probability `Bin(n, p_n){k}` tends to the Poisson probability `Po(μ){k}`. -/
theorem tendsto_binomial_poissonMeasure {p : ℕ → I} {μ : ℝ≥0}
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 (μ : ℝ))) (k : ℕ) :
    Tendsto (fun n : ℕ => (binomial n (p n)).real {k}) atTop
      (𝓝 ((poissonMeasure μ).real {k})) := by
  simp only [binomial_real_singleton, poissonMeasure_real_singleton]
  exact tendsto_choose_mul_pow_of_tendsto_mul_atTop (p := fun n => (p n : ℝ)) k hMean

/-- **Poisson limit of radioactive counting.** For `n` nuclei with decay constant `λ_n ≥ 0`
counted for the time `t ≥ 0`, if the expected count `n (1 − e^{−λ_n t})` tends to `μ`, then the
probability `Bin(n, 1 − e^{−λ_n t}){k}` of `k` counts tends to `e^{−μ} μ^k / k!`. -/
theorem tendsto_decayCount_poisson {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) {t : ℝ} (ht : 0 ≤ t)
    {μ : ℝ≥0}
    (hMean : Tendsto (fun n : ℕ => (n : ℝ) * (1 - Real.exp (-(lam n * t)))) atTop (𝓝 (μ : ℝ)))
    (k : ℕ) :
    Tendsto (fun n : ℕ => (binomial n (decayProb (lam n) t)).real {k}) atTop
      (𝓝 (Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ k / k.factorial)) := by
  have hcoe : ∀ n, (decayProb (lam n) t : ℝ) = 1 - Real.exp (-(lam n * t)) :=
    fun n => decayProb_coe (mul_nonneg (hlam n) ht)
  have := tendsto_binomial_poissonMeasure (p := fun n => decayProb (lam n) t) (μ := μ)
    (by simpa only [hcoe] using hMean) k
  rwa [poissonMeasure_real_singleton] at this

/-- First factorial moment of `Po(μ)`: `Σ n e^{−μ} μ^n / n! · n = μ`. -/
private theorem hasSum_poisson_mul_natCast (μ : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n.factorial * n) μ := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, sub_zero]
  have := (hasSum_one_poissonMeasure μ).mul_left (μ : ℝ)
  rw [mul_one] at this
  convert this using 1
  funext n
  rw [Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- Second factorial moment of `Po(μ)`: `Σ n e^{−μ} μ^n / n! · n (n − 1) = μ²`. -/
private theorem hasSum_poisson_mul_descFactorial (μ : ℝ≥0) :
    HasSum (fun n : ℕ => Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n.factorial * (n * (n - 1)))
      ((μ : ℝ) ^ 2) := by
  rw [← hasSum_nat_add_iff' 2]
  simp [Finset.sum_range_succ]
  have := (hasSum_one_poissonMeasure μ).mul_left ((μ : ℝ) ^ 2)
  rw [mul_one] at this
  convert this using 1
  funext n
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- **Poisson mean.** The mean of `Po(μ)` is `μ`. -/
theorem integral_poissonMeasure_natCast (μ : ℝ≥0) :
    ∫ n, (n : ℝ) ∂(poissonMeasure μ) = μ := by
  rw [integral_poissonMeasure]
  exact (hasSum_poisson_mul_natCast μ).tsum_eq

/-- **Poisson variance equals the mean.** The variance of `Po(μ)` is `μ`. -/
theorem variance_poissonMeasure (μ : ℝ≥0) :
    variance (fun n : ℕ => (n : ℝ)) (poissonMeasure μ) = μ := by
  rw [variance_eq_integral (Measurable.of_discrete).aemeasurable, integral_poissonMeasure_natCast,
    integral_poissonMeasure]
  have h := ((hasSum_poisson_mul_descFactorial μ).add
    ((hasSum_poisson_mul_natCast μ).mul_left (1 - 2 * (μ : ℝ)))).add
    ((hasSum_one_poissonMeasure μ).mul_left ((μ : ℝ) ^ 2))
  have hval : (μ : ℝ) ^ 2 + (1 - 2 * (μ : ℝ)) * μ + (μ : ℝ) ^ 2 * 1 = μ := by ring
  rw [hval] at h
  refine HasSum.tsum_eq ?_
  convert h using 1
  funext n
  simp only [smul_eq_mul]
  ring

/-- The real series behind thinning:
`Σ n e^{−μ} μ^n / n! · C(n, k) ε^k (1 − ε)^{n−k} = e^{−εμ} (εμ)^k / k!`. -/
private theorem hasSum_thinning (μ : ℝ≥0) (ε : I) (k : ℕ) :
    HasSum (fun n : ℕ => Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n.factorial *
      ((n.choose k) * (ε : ℝ) ^ k * (1 - ε) ^ (n - k)))
      (Real.exp (-((ε : ℝ) * μ)) * ((ε : ℝ) * μ) ^ k / k.factorial) := by
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k, Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ i / i.factorial *
      ((i.choose k) * (ε : ℝ) ^ k * (1 - ε) ^ (i - k)) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]; simp
  rw [hzero, sub_zero]
  have hexp := NormedSpace.expSeries_div_hasSum_exp ((μ : ℝ) * (1 - ε))
  rw [← Real.exp_eq_exp_ℝ] at hexp
  have := hexp.mul_left (Real.exp (-(μ : ℝ)) * ((ε : ℝ) * μ) ^ k / k.factorial)
  convert this using 1
  · funext m
    have hc : ((m + k).choose k : ℝ) * m.factorial * k.factorial = (m + k).factorial := by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial m k
    rw [Nat.add_sub_cancel]
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    have hch : ((m + k).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [← hc]
    simp only [mul_pow]
    field_simp
    ring
  · rw [show Real.exp (-((ε : ℝ) * μ)) = Real.exp (-(μ : ℝ)) * Real.exp ((μ : ℝ) * (1 - ε)) by
      rw [← Real.exp_add]; ring_nf]
    ring

/-- **Thinning by a detector of fixed efficiency.** A Poisson(`μ`) number of decays, each detected
independently with probability `ε` (given `n` decays, `Bin(n, ε)` detections), gives a
Poisson(`ε μ`) number of detections. -/
theorem poissonMeasure_bind_binomial (μ : ℝ≥0) (ε : I) :
    (poissonMeasure μ).bind (fun n => binomial n ε) = poissonMeasure (toNNReal ε * μ) := by
  refine Measure.ext_of_singleton fun k => ?_
  rw [Measure.bind_apply (measurableSet_singleton k) (Measurable.of_discrete).aemeasurable,
    poissonMeasure_singleton, poissonMeasure, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, binomial_singleton, smul_eq_mul]
  have hnn : ∀ n : ℕ, 0 ≤ Real.exp (-(μ : ℝ)) * (μ : ℝ) ^ n / n.factorial *
      ((n.choose k) * (ε : ℝ) ^ k * (1 - ε) ^ (n - k)) := fun n =>
    mul_nonneg (by positivity) binomial_nonneg
  rw [tsum_congr fun n => (ENNReal.ofReal_mul (by positivity)).symm,
    ← ENNReal.ofReal_tsum_of_nonneg hnn (hasSum_thinning μ ε k).summable,
    (hasSum_thinning μ ε k).tsum_eq]
  simp

end Coelestis.Nuclear
