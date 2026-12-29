import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# PS-07 · Ideal chain statistics: freely jointed and freely rotating chains (proof)

Proofs of the statements in `CoelestisStatements/SoftMatter/FreelyJointedChain.lean`, under the
same names; see that file for the theory, the setting and what is not covered.

Proof sketch:
1. `‖∑ᵢ rᵢ‖² = ∑ᵢ ∑ⱼ ⟪rᵢ, rⱼ⟫` pointwise, and the integral of a finite sum is the sum of the
   integrals: this gives `⟨‖R‖²⟩ = ∑ᵢⱼ ⟨⟪rᵢ, rⱼ⟫⟩`. With `δᵢⱼ b²` correlations only the `N`
   diagonal terms survive.
2. Freely jointed chain from independence: bonds of length `b` are bounded, hence integrable;
   inversion symmetry gives `⟨rᵢ⟩ = ⟨-rᵢ⟩`, so `⟨rᵢ⟩ = 0`; for `i ≠ j` Mathlib's
   `IndepFun.integral_bilin` applied to the inner product gives `⟨⟪rᵢ, rⱼ⟫⟩ = ⟪⟨rᵢ⟩, ⟨rⱼ⟩⟫ = 0`,
   and `⟨⟪rᵢ, rᵢ⟫⟩ = b²`.
3. Lattice model: for `i ≠ j`, splitting a conformation `σ` into its `j`-th bond and the rest
   (`Equiv.piSplitAt`) turns `∑_σ ⟪e(σᵢ), e(σⱼ)⟫` into `∑_rest ⟪e(σᵢ), ∑_d e d⟫ = 0`.
4. Freely rotating chain: `S(N) = ∑_{i,j<N} c^|i-j|` satisfies `S(N+1) = S(N) + 1 + 2 ∑_{i<N} c^(N-i)`
   and `(1 - c) ∑_{i<N} c^(N-i) = c (1 - c^N)`; induction gives the closed form. Dividing by `N b²`
   leaves `(1 + c)/(1 - c) - 2c/(1 - c)² · (1 - c^N)/N`, and `c^N → 0`, `1/N → 0`.

Catalogue id PS-07 (propositions PS-07.1–PS-07.11).
-/

namespace Coelestis.SoftMatter

open MeasureTheory ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Mean end-to-end vector vanishes.** If every bond vector `r i` of a chain of `N` bonds is
integrable with mean zero, the end-to-end vector `R = ∑ᵢ rᵢ` has mean zero: `⟨R⟩ = 0`. -/
theorem endToEnd_mean_eq_zero [CompleteSpace E] {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E)
    (hint : ∀ i, Integrable (r i) μ) (hmean : ∀ i, ∫ ω, r i ω ∂μ = 0) :
    ∫ ω, ∑ i, r i ω ∂μ = 0 := by
  rw [integral_finsetSum _ (fun i _ => hint i)]
  simp [hmean]

/-- **Mean-square end-to-end distance as a sum of bond correlations.** For any chain of `N` bonds
whose pair products `⟪rᵢ, rⱼ⟫` are integrable, `⟨‖R‖²⟩ = ∑ᵢ ∑ⱼ ⟨⟪rᵢ, rⱼ⟫⟩`. -/
theorem endToEnd_meanSq_eq_sum_correlations {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = ∑ i, ∑ j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ := by
  have h : ∀ ω, ‖∑ i, r i ω‖ ^ 2 = ∑ i, ∑ j, ⟪r i ω, r j ω⟫ := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  simp_rw [h]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hint i j)]

/-- **Freely jointed chain, `⟨R²⟩ = N b²` (uncorrelated bonds).** If the bond correlations are
`⟨⟪rᵢ, rⱼ⟫⟩ = b²` for `i = j` and `0` for `i ≠ j`, then `⟨‖R‖²⟩ = N b²`. -/
theorem freelyJointed_meanSq {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E) (b : ℝ)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = if i = j then b ^ 2 else 0) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = N * b ^ 2 := by
  rw [endToEnd_meanSq_eq_sum_correlations r hint]
  simp [hcorr]

/-- **Freely jointed chain from independent, randomly oriented bonds.** On a probability space,
let the `N` bond vectors be a.e. strongly measurable, of length `b` almost surely, pairwise
independent, and each distributed symmetrically under inversion `r ↦ -r` (as for a uniformly
oriented bond). Then `⟨R⟩ = 0` and `⟨‖R‖²⟩ = N b²`. -/
theorem freelyJointed_of_indep [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} (r : Fin N → Ω → E) (b : ℝ)
    (hmeas : ∀ i, AEStronglyMeasurable (r i) μ)
    (hlen : ∀ i, ∀ᵐ ω ∂μ, ‖r i ω‖ = b)
    (hsymm : ∀ i, μ.map (r i) = μ.map (fun ω => -r i ω))
    (hindep : Pairwise fun i j => IndepFun (r i) (r j) μ) :
    ∫ ω, ∑ i, r i ω ∂μ = 0 ∧ ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ = N * b ^ 2 := by
  have hint : ∀ i, Integrable (r i) μ := fun i =>
    Integrable.of_bound (hmeas i) b ((hlen i).mono fun ω h => h.le)
  have hmean : ∀ i, ∫ ω, r i ω ∂μ = 0 := by
    intro i
    have hm : AEMeasurable (r i) μ := (hmeas i).aemeasurable
    have hm' : AEMeasurable (fun ω => -r i ω) μ := hm.neg
    have h1 : ∫ ω, r i ω ∂μ = ∫ x, x ∂(μ.map (r i)) :=
      (integral_map hm (hmeas i).aestronglyMeasurable_id_map).symm
    have h2 : ∫ x, x ∂(μ.map (fun ω => -r i ω)) = ∫ ω, -r i ω ∂μ :=
      integral_map hm' (hmeas i).neg.aestronglyMeasurable_id_map
    rw [hsymm i] at h1
    rw [h2, integral_neg] at h1
    have : (2 : ℝ) • ∫ ω, r i ω ∂μ = 0 := by
      rw [two_smul]; nth_rewrite 1 [h1]; simp
    simpa using this
  have hint2 : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ := by
    intro i j
    refine Integrable.of_bound ((hmeas i).inner (hmeas j)) (b * b) ?_
    filter_upwards [hlen i, hlen j] with ω hi hj
    rw [Real.norm_eq_abs]
    calc |⟪r i ω, r j ω⟫| ≤ ‖r i ω‖ * ‖r j ω‖ := abs_real_inner_le_norm _ _
      _ = b * b := by rw [hi, hj]
  refine ⟨endToEnd_mean_eq_zero r hint hmean, freelyJointed_meanSq r b hint2 ?_⟩
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have : (fun ω => ⟪r i ω, r i ω⟫) =ᵐ[μ] fun _ => b ^ 2 := by
      filter_upwards [hlen i] with ω h
      rw [real_inner_self_eq_norm_sq, h]
    rw [integral_congr_ae this]
    simp
  · simp only [hij, ite_false]
    have := (hindep hij).integral_bilin (hint i) (hint j) (innerSL ℝ)
    rw [hmean i, hmean j] at this
    simp only [map_zero] at this
    rw [← this]
    rfl

/- Auxiliary: `(∑_{i<N} c^(N-i)) (1-c) = c (1 - c^N)`. -/
private lemma geom_tail (c : ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, c ^ (N - i)) * (1 - c) = c * (1 - c ^ N) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, pow_one]
    have : ∑ i ∈ Finset.range n, c ^ (n + 1 - i) = c * ∑ i ∈ Finset.range n, c ^ (n - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
    rw [this]
    linear_combination c * ih

private lemma natAbs_sub_eq (i N : ℕ) (h : i ≤ N) : Int.natAbs ((i : ℤ) - N) = N - i := by
  omega

private lemma natAbs_sub_eq' (i N : ℕ) (h : i ≤ N) : Int.natAbs ((N : ℤ) - i) = N - i := by
  omega

/- Auxiliary: the double sum `∑_{i,j<N} c^|i-j|` in closed form. -/
private lemma sum_corr_range (c : ℝ) (hc : c ≠ 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, c ^ Int.natAbs ((i : ℤ) - j) =
      N * (1 + c) / (1 - c) - 2 * c * (1 - c ^ N) / (1 - c) ^ 2 := by
  have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
  induction N with
  | zero => simp
  | succ n ih =>
    have hrow : ∑ i ∈ Finset.range n, c ^ Int.natAbs ((i : ℤ) - n) =
        ∑ i ∈ Finset.range n, c ^ (n - i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [natAbs_sub_eq i n (Finset.mem_range.mp hi).le]
    have hcol : ∑ j ∈ Finset.range n, c ^ Int.natAbs ((n : ℤ) - j) =
        ∑ i ∈ Finset.range n, c ^ (n - i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [natAbs_sub_eq' i n (Finset.mem_range.mp hi).le]
    have hsplit : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        c ^ Int.natAbs ((i : ℤ) - j) =
        (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, c ^ Int.natAbs ((i : ℤ) - j)) +
          2 * ∑ i ∈ Finset.range n, c ^ (n - i) + 1 := by
      rw [Finset.sum_range_succ]
      simp_rw [Finset.sum_range_succ (n := n)]
      rw [Finset.sum_add_distrib, hrow, hcol]
      simp; ring
    have hg := geom_tail c n
    have hg' : ∑ i ∈ Finset.range n, c ^ (n - i) = c * (1 - c ^ n) / (1 - c) := by
      field_simp; linear_combination hg
    rw [hsplit, ih, hg']
    field_simp
    push_cast
    ring

/-- **Freely rotating chain, exact finite-`N` result.** If the bond correlations decay as
`⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|` with `c ≠ 1` (for the freely rotating chain `c = cos θ`), then
`⟨‖R‖²⟩ = N b² (1 + c)/(1 - c) - 2 b² c (1 - c^N)/(1 - c)²`. -/
theorem freelyRotating_meanSq {μ : Measure Ω} {N : ℕ} (r : Fin N → Ω → E) (b c : ℝ)
    (hc : c ≠ 1)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * c ^ Int.natAbs ((i : ℤ) - j)) :
    ∫ ω, ‖∑ i, r i ω‖ ^ 2 ∂μ =
      N * b ^ 2 * (1 + c) / (1 - c) - 2 * b ^ 2 * c * (1 - c ^ N) / (1 - c) ^ 2 := by
  rw [endToEnd_meanSq_eq_sum_correlations r hint]
  simp_rw [hcorr, ← Finset.mul_sum]
  have h := sum_corr_range c hc N
  rw [Finset.sum_range (fun i => ∑ j ∈ Finset.range N, c ^ Int.natAbs ((i : ℤ) - j))] at h
  simp_rw [Finset.sum_range (fun j => c ^ Int.natAbs (((_ : ℕ) : ℤ) - j))] at h
  rw [h]
  ring

/-- **Freely rotating chain, characteristic ratio `C_∞ = (1 + c)/(1 - c)`.** For an infinite
sequence of bonds with `⟨⟪rᵢ, rⱼ⟫⟩ = b² c^|i-j|`, `b ≠ 0` and `|c| < 1`, the characteristic ratio
`C_N = ⟨‖R_N‖²⟩/(N b²)` of the first `N` bonds tends to `(1 + c)/(1 - c)` as `N → ∞`. -/
theorem freelyRotating_characteristicRatio {μ : Measure Ω} (r : ℕ → Ω → E) (b c : ℝ)
    (hb : b ≠ 0) (hc : |c| < 1)
    (hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ)
    (hcorr : ∀ i j : ℕ, ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * c ^ Int.natAbs ((i : ℤ) - j)) :
    Tendsto (fun N : ℕ => (∫ ω, ‖∑ i ∈ Finset.range N, r i ω‖ ^ 2 ∂μ) / (N * b ^ 2))
      atTop (𝓝 ((1 + c) / (1 - c))) := by
  have hc1 : c ≠ 1 := by intro h; rw [h] at hc; norm_num at hc
  have h1c : (1 - c) ≠ 0 := sub_ne_zero.mpr (Ne.symm hc1)
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have key : ∀ N : ℕ, 1 ≤ N → (∫ ω, ‖∑ i ∈ Finset.range N, r i ω‖ ^ 2 ∂μ) / (N * b ^ 2) =
      (1 + c) / (1 - c) - 2 * c / (1 - c) ^ 2 * ((1 - c ^ N) * (1 / (N : ℝ))) := by
    intro N hN
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have h := freelyRotating_meanSq (μ := μ) (N := N) (fun i : Fin N => r i) b c hc1
      (fun i j => hint i j) (fun i j => hcorr i j)
    have hsum : ∀ ω, ∑ i ∈ Finset.range N, r i ω = ∑ i : Fin N, r i ω := fun ω =>
      (Fin.sum_univ_eq_sum_range (fun i => r i ω) N).symm
    simp_rw [hsum, h]
    field_simp
  have hpow : Tendsto (fun N : ℕ => c ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc
  have hlim : Tendsto (fun N : ℕ =>
      (1 + c) / (1 - c) - 2 * c / (1 - c) ^ 2 * ((1 - c ^ N) * (1 / (N : ℝ))))
      atTop (𝓝 ((1 + c) / (1 - c) - 2 * c / (1 - c) ^ 2 * ((1 - 0) * 0))) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul
      ((tendsto_const_nhds.sub hpow).mul tendsto_one_div_atTop_nhds_zero_nat))
  simp only [sub_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (key N hN).symm

private lemma lattice_cross_sum {D : Type*} [Fintype D] (e : D → E) (hsum : ∑ d, e d = 0)
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ∑ σ : Fin N → D, ⟪e (σ i), e (σ j)⟫ = 0 := by
  classical
  rw [← (Equiv.piSplitAt j (fun _ => D)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have : ∀ a : D, (Equiv.piSplitAt j (fun _ => D)).symm (a, τ) i = τ ⟨i, hij⟩ := fun a => by
    simp [Equiv.piSplitAt, hij]
  have h2 : ∀ a : D, (Equiv.piSplitAt j (fun _ => D)).symm (a, τ) j = a := fun a => by
    simp [Equiv.piSplitAt]
  simp_rw [this, h2, ← inner_sum, hsum, inner_zero_right]

omit [InnerProductSpace ℝ E] in
private lemma lattice_single_sum {D : Type*} [Fintype D] (e : D → E) (hsum : ∑ d, e d = 0)
    {N : ℕ} (i : Fin N) : ∑ σ : Fin N → D, e (σ i) = 0 := by
  classical
  rw [← (Equiv.piSplitAt i (fun _ => D)).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun τ _ => ?_
  have h2 : ∀ a : D, (Equiv.piSplitAt i (fun _ => D)).symm (a, τ) i = a := fun a => by
    simp [Equiv.piSplitAt]
  simp_rw [h2, hsum]

/-- **Discrete freely jointed chain (lattice model).** Each bond takes one of finitely many
directions `e d` (`d : D`), all of length `b` and summing to zero (e.g. the six directions
`±b x̂, ±b ŷ, ±b ẑ` of the simple cubic lattice). Averaged with equal weight over all `|D|^N`
conformations of `N` bonds, the end-to-end vector has mean `0` and mean square `N b²`. -/
theorem latticeChain_average {D : Type*} [Fintype D] [Nonempty D] (e : D → E) (b : ℝ)
    (hsum : ∑ d, e d = 0) (hlen : ∀ d, ‖e d‖ = b) (N : ℕ) :
    ((Fintype.card D : ℝ) ^ N)⁻¹ • ∑ σ : Fin N → D, ∑ i, e (σ i) = 0 ∧
      (∑ σ : Fin N → D, ‖∑ i, e (σ i)‖ ^ 2) / (Fintype.card D : ℝ) ^ N = N * b ^ 2 := by
  constructor
  · rw [Finset.sum_comm]
    simp [lattice_single_sum e hsum]
  · have hD : (Fintype.card D : ℝ) ^ N ≠ 0 := by positivity
    have h : ∀ σ : Fin N → D, ‖∑ i, e (σ i)‖ ^ 2 = ∑ i, ∑ j, ⟪e (σ i), e (σ j)⟫ := by
      intro σ
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
    simp_rw [h]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin N → D)))]
    have hterm : ∀ i j : Fin N, ∑ σ : Fin N → D, ⟪e (σ i), e (σ j)⟫ =
        if i = j then (Fintype.card D : ℝ) ^ N * b ^ 2 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp [hlen]
      · simp [hij, lattice_cross_sum e hsum hij]
    simp_rw [hterm]
    simp
    field_simp

/-- **The freely rotating chain model.** Bonds `r i` (with orthonormal frames `u i`, `v i`
perpendicular to `r i`) are adapted to a filtration `F` of the past; the first bond has length
`b`; each next bond makes the fixed angle `θ` with the previous one,
`r (i+1) = cos θ · r i + b sin θ (cos φ_{i+1} · u i + sin φ_{i+1} · v i)`,
where the torsion angle `φ_{i+1}` is uniform on `[0, 2π)` and independent of the past `F i`. -/
def IsFreelyRotatingChain (μ : Measure Ω) (F : ℕ → MeasurableSpace Ω) (r u v : ℕ → Ω → E)
    (φ : ℕ → Ω → ℝ) (b θ : ℝ) : Prop :=
  (∀ i, F i ≤ ‹MeasurableSpace Ω›) ∧ Monotone F ∧
  (∀ i, StronglyMeasurable[F i] (r i) ∧ StronglyMeasurable[F i] (u i) ∧
    StronglyMeasurable[F i] (v i)) ∧
  (∀ ω, ‖r 0 ω‖ = b) ∧
  (∀ i ω, ‖u i ω‖ = 1 ∧ ‖v i ω‖ = 1 ∧ ⟪u i ω, v i ω⟫ = 0 ∧ ⟪r i ω, u i ω⟫ = 0 ∧
    ⟪r i ω, v i ω⟫ = 0) ∧
  (∀ i ω, r (i + 1) ω = Real.cos θ • r i ω +
    (b * Real.sin θ) • (Real.cos (φ (i + 1) ω) • u i ω + Real.sin (φ (i + 1) ω) • v i ω)) ∧
  (∀ i, pdf.IsUniform (φ (i + 1)) (Set.Ico 0 (2 * Real.pi)) μ ∧
    Indep (MeasurableSpace.comap (φ (i + 1)) inferInstance) (F i) μ)

/-! ## PS-07.8–PS-07.9 · Gaussian end-to-end distribution (central limit theorem)

Restores the Gaussian part of the ideal-chain theory. An isotropic bond of fixed length `b` in
`ℝ^d` has mean `0` and covariance `(b²/d) I` (proved from invariance of its law under every linear
isometry, using only a coordinate sign flip, a coordinate swap and `|r|² = b²`). For i.i.d. such
bonds in `ℝ³`, Mathlib's multivariate central limit theorem
(`ProbabilityTheory.tendstoInDistribution_inv_sqrt_smul_sum`) then gives
`R_N/√N → N(0, (b²/3) I)` in distribution. Statement and proof added by Claude Opus 5.5 medium,
2026-12-25.
-/

section GaussianLimit

/-- The linear isometry of `EuclideanSpace ℝ ι` that reverses the sign of coordinate `i`. -/
private noncomputable def coordFlip {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun k => if k = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

private lemma coordFlip_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i k : ι)
    (x : EuclideanSpace ℝ ι) : coordFlip i x k = if k = i then -x k else x k := by
  by_cases h : k = i <;> simp [coordFlip, h]

/-- **Moments of an isotropic bond.** Let a random bond vector `X` in `ℝ^d` (`d = card ι ≥ 1`)
have length `b` almost surely and a distribution invariant under every linear isometry
(isotropy). Then `X` has mean `0` and covariance matrix `(b² / d) I`. -/
theorem isotropicBond_moments {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → EuclideanSpace ℝ ι) (b : ℝ)
    (hmeas : AEMeasurable X μ) (hlen : ∀ᵐ ω ∂μ, ‖X ω‖ = b)
    (hiso : ∀ U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
      μ.map (fun ω => U (X ω)) = μ.map X) :
    μ[X] = 0 ∧
      ∀ i j, cov[(X · i), (X · j); μ] =
        ((b ^ 2 / Fintype.card ι) • (1 : Matrix ι ι ℝ)) i j := by
  -- invariance of expectations under an isometry
  have keyR : ∀ (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
      (g : EuclideanSpace ℝ ι → ℝ), Continuous g →
      ∫ ω, g (U (X ω)) ∂μ = ∫ ω, g (X ω) ∂μ := by
    intro U g hg
    have hUX : AEMeasurable (fun ω => U (X ω)) μ := U.continuous.measurable.comp_aemeasurable hmeas
    rw [← integral_map hUX hg.aestronglyMeasurable, hiso U,
      integral_map hmeas hg.aestronglyMeasurable]
  have keyE : ∫ ω, -X ω ∂μ = ∫ ω, X ω ∂μ := by
    have hUX : AEMeasurable (fun ω => (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (X ω)) μ :=
      (LinearIsometryEquiv.neg ℝ).continuous.measurable.comp_aemeasurable hmeas
    have h := integral_map hUX (f := id) aestronglyMeasurable_id
    rw [hiso, integral_map hmeas aestronglyMeasurable_id] at h
    simpa using h.symm
  have hX : MemLp X 2 μ :=
    MemLp.of_bound hmeas.aestronglyMeasurable b (hlen.mono fun ω h => h.le)
  have hXi : ∀ i, MemLp (X · i) 2 μ := fun i => memLp_piLp_iff.1 hX i
  have hmean_i : ∀ i, μ[(X · i)] = 0 := by
    intro i
    have h := keyR (LinearIsometryEquiv.neg ℝ) (fun x : EuclideanSpace ℝ ι => x i) (by fun_prop)
    simp only [LinearIsometryEquiv.coe_neg, PiLp.neg_apply, integral_neg] at h
    linarith
  refine ⟨?_, ?_⟩
  · have h := keyE
    rw [integral_neg] at h
    have h2 : (2 : ℝ) • μ[X] = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; simp
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  · -- second moments
    have hint : ∀ k, Integrable (fun ω => X ω k * X ω k) μ :=
      fun k => (hXi k).integrable_mul (hXi k)
    have hdiag : ∀ i j, ∫ ω, X ω i * X ω i ∂μ = ∫ ω, X ω j * X ω j ∂μ := by
      intro i j
      have hfun : ∀ x : EuclideanSpace ℝ ι,
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) x) i *
            (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j) x) i = x j * x j := by
        intro x
        simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
      have h := keyR (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j))
        (fun x : EuclideanSpace ℝ ι => x i * x i) (by fun_prop)
      simp only [hfun] at h
      exact h.symm
    have hsum : ∑ k, ∫ ω, X ω k * X ω k ∂μ = b ^ 2 := by
      rw [← integral_finsetSum _ (fun k _ => hint k)]
      have : (fun ω => ∑ k, X ω k * X ω k) =ᵐ[μ] fun _ => b ^ 2 := by
        filter_upwards [hlen] with ω hω
        rw [← hω, EuclideanSpace.real_norm_sq_eq]
        simp [sq]
      rw [integral_congr_ae this]
      simp
    have hsecond : ∀ i j, ∫ ω, X ω i * X ω j ∂μ =
        if i = j then b ^ 2 / Fintype.card ι else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        have hall : ∑ k, ∫ ω, X ω k * X ω k ∂μ =
            (Fintype.card ι : ℝ) * ∫ ω, X ω i * X ω i ∂μ := by
          rw [Finset.sum_congr rfl (fun k _ => hdiag k i)]
          simp
        have hcard : (Fintype.card ι : ℝ) ≠ 0 := by positivity
        rw [hsum] at hall
        rw [eq_div_iff hcard]
        linarith [hall]
      · rw [ite_eq_right hij]
        have hfun : ∀ x : EuclideanSpace ℝ ι,
            (coordFlip i x) i * (coordFlip i x) j = -(x i * x j) := by
          intro x
          rw [coordFlip_apply, coordFlip_apply, ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
          ring
        have h := keyR (coordFlip i) (fun x : EuclideanSpace ℝ ι => x i * x j) (by fun_prop)
        simp only [hfun, integral_neg] at h
        linarith
    intro i j
    rw [covariance_eq_sub (hXi i) (hXi j), hmean_i i, hmean_i j, mul_zero, sub_zero]
    change ∫ ω, X ω i * X ω j ∂μ = _
    rw [hsecond i j, Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j <;> simp [hij]

/-- **Gaussian end-to-end distribution of the freely jointed chain (Kuhn).** Let the bonds
`r 0, r 1, …` of a chain in `ℝ³` be independent and identically distributed, each of length `b`
almost surely and isotropically oriented (its law invariant under every rotation and reflection).
Then the rescaled end-to-end vector `R_N / √N = (√N)⁻¹ ∑_{i<N} rᵢ` converges in distribution to
the centred Gaussian with covariance `(b²/3) I`, i.e. density `(3/(2π N b²))^{3/2}
exp(−3R²/(2N b²))` for `R_N`. -/
theorem freelyJointed_gaussian_limit {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (r : ℕ → Ω → EuclideanSpace ℝ (Fin 3)) (b : ℝ)
    (hlen : ∀ᵐ ω ∂μ, ‖r 0 ω‖ = b)
    (hiso : ∀ U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      μ.map (fun ω => U (r 0 ω)) = μ.map (r 0))
    (hindep : iIndepFun r μ) (hident : ∀ i, IdentDistrib (r i) (r 0) μ μ)
    (Y : Ω' → EuclideanSpace ℝ (Fin 3))
    (hY : HasLaw Y (multivariateGaussian 0 ((b ^ 2 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) ν) :
    TendstoInDistribution (fun (N : ℕ) ω => (√(N : ℝ))⁻¹ • ∑ i ∈ Finset.range N, r i ω) atTop Y
      (fun _ => μ) ν := by
  have hmeas : AEMeasurable (r 0) μ := (hident 0).aemeasurable_fst
  obtain ⟨hmean, hcov⟩ := isotropicBond_moments (r 0) b hmeas hlen hiso
  have hX : MemLp (r 0) 2 μ :=
    MemLp.of_bound hmeas.aestronglyMeasurable b (hlen.mono fun ω h => h.le)
  have hcov3 : ∀ i j, cov[(r 0 · i), (r 0 · j); μ] =
      ((b ^ 2 / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := by
    intro i j; rw [hcov i j]; simp
  exact tendstoInDistribution_inv_sqrt_smul_sum hY hmean hcov3 hX hindep hident

end GaussianLimit

/-! ## PS-07.10–PS-07.11 · The freely rotating chain correlation law from the chain model

Closes the derivation that PS-07.6 and PS-10.9 took as a hypothesis. The model
(`IsFreelyRotatingChain`): bonds of length `b`, each making the fixed angle `θ` with the previous
bond, `r_{i+1} = cos θ · rᵢ + b sin θ (cos φ_{i+1} · uᵢ + sin φ_{i+1} · vᵢ)` with an orthonormal frame
`uᵢ, vᵢ ⟂ rᵢ` determined by the past, and torsion angles `φ_{i+1}` uniform on `[0, 2π)` and
independent of the past (a filtration `F` to which `r`, `u`, `v` are adapted). Then every bond has
length `b`, the torsion terms average to zero, and `⟨rᵢ · rⱼ⟩ = b² cos^|i−j| θ` (PS-07.10); with
PS-07.6 this gives the exact `⟨R²⟩` of the model (PS-07.11). Statement and proof added by
Claude Opus 5.5 medium, 2026-12-25.
-/

section FreelyRotatingModel

/-- Every bond of the model has length `b`. -/
private lemma IsFreelyRotatingChain.norm_eq {μ : Measure Ω} {F : ℕ → MeasurableSpace Ω}
    {r u v : ℕ → Ω → E} {φ : ℕ → Ω → ℝ} {b θ : ℝ}
    (h : IsFreelyRotatingChain μ F r u v φ b θ) : ∀ i ω, ‖r i ω‖ = b := by
  obtain ⟨-, -, -, h0, hframe, hrec, -⟩ := h
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    intro ω
    obtain ⟨hu1, hv1, huv, hru, hrv⟩ := hframe i ω
    have hb0 : 0 ≤ b := ih ω ▸ norm_nonneg _
    set w := Real.cos (φ (i + 1) ω) • u i ω + Real.sin (φ (i + 1) ω) • v i ω with hwdef
    have hw : ‖w‖ ^ 2 = 1 := by
      rw [hwdef, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, hu1, hv1,
        real_inner_smul_left, real_inner_smul_right, huv]
      simp only [Real.norm_eq_abs, sq_abs, one_pow, mul_one, mul_zero, add_zero]
      exact Real.cos_sq_add_sin_sq _
    have hrw : ⟪r i ω, w⟫ = 0 := by
      rw [hwdef, inner_add_right, real_inner_smul_right, real_inner_smul_right, hru, hrv]
      ring
    have hsq : ‖r (i + 1) ω‖ ^ 2 = b ^ 2 := by
      rw [hrec i ω, ← hwdef, norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, hw,
        ih ω, real_inner_smul_left, real_inner_smul_right, hrw]
      simp only [Real.norm_eq_abs, sq_abs, mul_zero, add_zero, mul_one]
      linear_combination b ^ 2 * Real.cos_sq_add_sin_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) hb0).1 hsq

private lemma integral_trig_uniform {μ : Measure Ω} {φ : Ω → ℝ}
    (hu : pdf.IsUniform φ (Set.Ico 0 (2 * Real.pi)) μ) :
    ∫ ω, Real.cos (φ ω) ∂μ = 0 ∧ ∫ ω, Real.sin (φ ω) ∂μ = 0 := by
  have h2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  constructor
  · rw [← integral_map hu.aemeasurable Real.continuous_cos.aestronglyMeasurable, hu.map_eq,
      ProbabilityTheory.cond, integral_smul_measure, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h2, integral_cos]
    simp
  · rw [← integral_map hu.aemeasurable Real.continuous_sin.aestronglyMeasurable, hu.map_eq,
      ProbabilityTheory.cond, integral_smul_measure, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h2, integral_sin]
    simp

/-- **Freely rotating chain correlation law (derived).** In the freely rotating chain model
(fixed bond angle `θ`, bond length `b`, torsion angles uniform on `[0, 2π)` and independent of
the past), every bond correlation is integrable and `⟨rᵢ · rⱼ⟩ = b² cos^|i−j| θ`. -/
theorem freelyRotating_correlation {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℕ → MeasurableSpace Ω} {r u v : ℕ → Ω → E} {φ : ℕ → Ω → ℝ} {b θ : ℝ}
    (h : IsFreelyRotatingChain μ F r u v φ b θ) (i j : ℕ) :
    Integrable (fun ω => ⟪r i ω, r j ω⟫) μ ∧
      ∫ ω, ⟪r i ω, r j ω⟫ ∂μ = b ^ 2 * Real.cos θ ^ Int.natAbs ((i : ℤ) - j) := by
  have hnorm := h.norm_eq
  obtain ⟨hFle, hmono, hsm, -, hframe, hrec, hφ⟩ := h
  -- measurability in the ambient σ-algebra
  have hr : ∀ i, StronglyMeasurable (r i) := fun i => (hsm i).1.mono (hFle i)
  have hu' : ∀ i, StronglyMeasurable (u i) := fun i => (hsm i).2.1.mono (hFle i)
  have hv' : ∀ i, StronglyMeasurable (v i) := fun i => (hsm i).2.2.mono (hFle i)
  have hbdd : ∀ (f g : Ω → E) (C : ℝ), StronglyMeasurable f → StronglyMeasurable g →
      (∀ ω, ‖f ω‖ * ‖g ω‖ ≤ C) → Integrable (fun ω => ⟪f ω, g ω⟫) μ := by
    intro f g C hf hg hC
    refine Integrable.of_bound (hf.inner hg).aestronglyMeasurable C
      (Eventually.of_forall fun ω => ?_)
    exact (norm_inner_le_norm _ _).trans (hC ω)
  have hint : ∀ i j, Integrable (fun ω => ⟪r i ω, r j ω⟫) μ := fun i j =>
    hbdd _ _ (b * b) (hr i) (hr j) (fun ω => by rw [hnorm i ω, hnorm j ω])
  -- the torsion terms average to zero
  have hzero : ∀ k i, k ≤ i → ∀ (w : ℕ → Ω → E), (∀ i, StronglyMeasurable[F i] (w i)) →
      (∀ i ω, ‖w i ω‖ = 1) →
      ∫ ω, Real.cos (φ (i + 1) ω) * ⟪r k ω, w i ω⟫ ∂μ = 0 ∧
      ∫ ω, Real.sin (φ (i + 1) ω) * ⟪r k ω, w i ω⟫ ∂μ = 0 := by
    intro k i hki w hw hw1
    have hgF : StronglyMeasurable[F i] (fun ω => ⟪r k ω, w i ω⟫) :=
      ((hsm k).1.mono (hmono hki)).inner (hw i)
    have hind : IndepFun (φ (i + 1)) (fun ω => ⟪r k ω, w i ω⟫) μ :=
      (IndepFun_iff_Indep _ _ _).2
        (indep_of_indep_of_le_right (hφ i).2 hgF.measurable.comap_le)
    have hgae : AEStronglyMeasurable (fun ω => ⟪r k ω, w i ω⟫) μ :=
      (hgF.mono (hFle i)).aestronglyMeasurable
    obtain ⟨hc, hs⟩ := integral_trig_uniform (hφ i).1
    constructor
    · have hmul := IndepFun.integral_fun_mul_eq_mul_integral
        (hind.comp Real.measurable_cos measurable_id)
        (Real.measurable_cos.comp_aemeasurable (hφ i).1.aemeasurable).aestronglyMeasurable hgae
      refine hmul.trans ?_
      change (∫ ω, Real.cos (φ (i + 1) ω) ∂μ) * _ = 0
      rw [hc, zero_mul]
    · have hmul := IndepFun.integral_fun_mul_eq_mul_integral
        (hind.comp Real.measurable_sin measurable_id)
        (Real.measurable_sin.comp_aemeasurable (hφ i).1.aemeasurable).aestronglyMeasurable hgae
      refine hmul.trans ?_
      change (∫ ω, Real.sin (φ (i + 1) ω) ∂μ) * _ = 0
      rw [hs, zero_mul]
  have hshift : ∀ k m, ∫ ω, ⟪r k ω, r (k + m) ω⟫ ∂μ = b ^ 2 * Real.cos θ ^ m := by
    intro k m
    induction m with
    | zero =>
      have : (fun ω => ⟪r k ω, r (k + 0) ω⟫) = fun _ => b ^ 2 := by
        funext ω; rw [add_zero, real_inner_self_eq_norm_sq, hnorm]
      rw [this]; simp
    | succ m ih =>
      set i := k + m with hi
      have hexp : (fun ω => ⟪r k ω, r (k + (m + 1)) ω⟫) = fun ω =>
          Real.cos θ * ⟪r k ω, r i ω⟫ + (b * Real.sin θ) *
            (Real.cos (φ (i + 1) ω) * ⟪r k ω, u i ω⟫ +
              Real.sin (φ (i + 1) ω) * ⟪r k ω, v i ω⟫) := by
        funext ω
        rw [show k + (m + 1) = i + 1 by omega, hrec i ω, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hku : StronglyMeasurable (fun ω => ⟪r k ω, u i ω⟫) := (hr k).inner (hu' i)
      have hkv : StronglyMeasurable (fun ω => ⟪r k ω, v i ω⟫) := (hr k).inner (hv' i)
      have hiu : Integrable (fun ω => Real.cos (φ (i + 1) ω) * ⟪r k ω, u i ω⟫) μ := by
        refine Integrable.of_bound ((Real.measurable_cos.comp_aemeasurable
          (hφ i).1.aemeasurable).aestronglyMeasurable.mul hku.aestronglyMeasurable) b
          (Eventually.of_forall fun ω => ?_)
        rw [norm_mul]
        have h1 : ‖Real.cos (φ (i + 1) ω)‖ ≤ 1 := by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
        have h2 : ‖⟪r k ω, u i ω⟫‖ ≤ b := by
          refine (norm_inner_le_norm _ _).trans ?_
          rw [hnorm k ω, (hframe i ω).1, mul_one]
        calc ‖Real.cos (φ (i + 1) ω)‖ * ‖⟪r k ω, u i ω⟫‖ ≤ 1 * b :=
              mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = b := one_mul b
      have hiv : Integrable (fun ω => Real.sin (φ (i + 1) ω) * ⟪r k ω, v i ω⟫) μ := by
        refine Integrable.of_bound ((Real.measurable_sin.comp_aemeasurable
          (hφ i).1.aemeasurable).aestronglyMeasurable.mul hkv.aestronglyMeasurable) b
          (Eventually.of_forall fun ω => ?_)
        rw [norm_mul]
        have h1 : ‖Real.sin (φ (i + 1) ω)‖ ≤ 1 := by
          rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
        have h2 : ‖⟪r k ω, v i ω⟫‖ ≤ b := by
          refine (norm_inner_le_norm _ _).trans ?_
          rw [hnorm k ω, (hframe i ω).2.1, mul_one]
        calc ‖Real.sin (φ (i + 1) ω)‖ * ‖⟪r k ω, v i ω⟫‖ ≤ 1 * b :=
              mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = b := one_mul b
      have hzu := (hzero k i (by omega) u (fun i => (hsm i).2.1) (fun i ω => (hframe i ω).1)).1
      have hzv := (hzero k i (by omega) v (fun i => (hsm i).2.2)
        (fun i ω => (hframe i ω).2.1)).2
      have hI1 : Integrable (fun ω => Real.cos θ * ⟪r k ω, r i ω⟫) μ := (hint k i).const_mul _
      have hI2 : Integrable (fun ω => b * Real.sin θ *
          (Real.cos (φ (i + 1) ω) * ⟪r k ω, u i ω⟫ +
            Real.sin (φ (i + 1) ω) * ⟪r k ω, v i ω⟫)) μ := (hiu.add hiv).const_mul _
      rw [hexp, integral_add hI1 hI2, integral_const_mul, integral_const_mul,
        integral_add hiu hiv, hzu, hzv, ih]
      ring
  refine ⟨hint i j, ?_⟩
  rcases le_total i j with hij | hij
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [hshift]; congr 2; omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
    have : (fun ω => ⟪r (j + m) ω, r j ω⟫) = fun ω => ⟪r j ω, r (j + m) ω⟫ :=
      funext fun ω => real_inner_comm _ _
    rw [this, hshift]; congr 2; omega

/-- **Freely rotating chain, exact `⟨R²⟩` from the model.** For the first `N` bonds of the
freely rotating chain model with `cos θ ≠ 1`,
`⟨R²⟩ = N b² (1 + c)/(1 − c) − 2 b² c (1 − c^N)/(1 − c)²`, `c = cos θ`; the correlation law is
derived (PS-07.10), not assumed. -/
theorem freelyRotating_meanSq_of_model {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : ℕ → MeasurableSpace Ω} {r u v : ℕ → Ω → E} {φ : ℕ → Ω → ℝ} {b θ : ℝ}
    (h : IsFreelyRotatingChain μ F r u v φ b θ) (hc : Real.cos θ ≠ 1) (N : ℕ) :
    ∫ ω, ‖∑ i ∈ Finset.range N, r i ω‖ ^ 2 ∂μ =
      N * b ^ 2 * (1 + Real.cos θ) / (1 - Real.cos θ) -
        2 * b ^ 2 * Real.cos θ * (1 - Real.cos θ ^ N) / (1 - Real.cos θ) ^ 2 := by
  have hsum : ∀ ω, ∑ i ∈ Finset.range N, r i ω = ∑ i : Fin N, r i ω := fun ω =>
    (Fin.sum_univ_eq_sum_range (fun i => r i ω) N).symm
  simp_rw [hsum]
  exact freelyRotating_meanSq (fun (i : Fin N) => r i) b (Real.cos θ) hc
    (fun i j => (freelyRotating_correlation h i j).1)
    (fun i j => (freelyRotating_correlation h i j).2)

end FreelyRotatingModel

end Coelestis.SoftMatter
