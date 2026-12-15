import ChemPaperLib.AnalyticalChemistry.UncertaintyPropagation
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF

/-!
# AN-08 · Linear calibration, standard addition and detection limit

**Theory.** A calibration measures responses `yᵢ` of standards with known amounts `xᵢ` and models
them by a straight line `y = a + b x` with sensitivity `b ≠ 0`. The ordinary least-squares line has
slope `b̂ = S_xy / S_xx` and intercept `â = ȳ − b̂ x̄`, where `x̄`, `ȳ` are the means,
`S_xx = Σ (xᵢ − x̄)²` and `S_xy = Σ (xᵢ − x̄)(yᵢ − ȳ)`. An unknown with response `y₀` is read off the
line by inverse prediction `x₀ = (y₀ − a) / b`. In standard addition the unknown amount `cₓ` is
spiked with known additions `cᵢ`; a matrix effect that changes only the sensitivity `k` gives
responses `k (cₓ + cᵢ)`, and the addition line has intercept-to-slope ratio `cₓ` (x-intercept
`−cₓ`) whatever `k` is. Currie (1968) set the critical level `L_C = z₁₋α σ₀`, above which a blank
reading (normal, mean `0`, standard deviation `σ₀`) is called "detected" with false-positive
probability `α`, and the detection limit `L_D = L_C + z₁₋β σ_D`, the true net signal whose
reading (normal, mean `L_D`, standard deviation `σ_D`) falls at or below `L_C` with
false-negative probability `β`.

**Setting and assumptions.** The standards are indexed by any finite type `ι`; the hypothesis
`∃ i j, x i ≠ x j` (not all standards equal) is what makes `S_xx > 0` and the fit unique.
Part 1 (least squares, exact recovery, linearity) is deterministic and needs no error model.
Unbiasedness (AN-08.5, AN-08.6) takes errors `εᵢ` on a probability space that are integrable with
mean zero; independence, equal variances and Gaussianity are not needed for it. The slope
variance `σ² / S_xx` (AN-08.7) is the AN-04 propagated variance `Σ (wᵢ σ)²` of the linear estimator
`b̂ = Σ wᵢ yᵢ` with independent homoscedastic errors of standard deviation `σ` (FormalChem's
first-order formula, exact here because `b̂` is linear in `y`); it is stated for `ι = Fin n`,
the index type of FormalChem's definition. The Currie part uses Mathlib's `gaussianReal`; the
standard normal quantile `z` is given by the hypothesis `Φ z = 1 − α` (`Φ = stdNormalCDF`,
Mathlib's `cdf (gaussianReal 0 1)`), and AN-08.13 proves that such a `z` exists and is unique
for `0 < α < 1`. Standard deviations are `ℝ≥0` with `σ > 0`.

**Proof sketch.** The residuals of the fitted line satisfy the normal equations `Σ rᵢ = 0` and
`Σ rᵢ xᵢ = 0`, so `RSS(a, b) = RSS(â, b̂) + Σ ((â − a) + (b̂ − b) xᵢ)²`; the last sum vanishes only
if `(a, b) = (â, b̂)` because two `xᵢ` differ. `b̂ = Σ wᵢ yᵢ` with `wᵢ = (xᵢ − x̄)/S_xx`, which
gives linearity, unbiasedness by linearity of the integral, and `Σ wᵢ² = 1/S_xx`. Currie: a
normal `N(μ, σ²)` is the image of `N(0, 1)` under `t ↦ μ + σ t` (`gaussianReal_map_const_mul`,
`gaussianReal_map_const_add`); `{t | σ t > z σ} = (z, ∞)` and `{t | L_D + σ_D t ≤ L_C} = {t | −t ≥ z}`,
and the standard normal is symmetric and has no atoms. Continuity and strict monotonicity of `Φ`
come from the absence of atoms and from `volume ≪ gaussianReal 0 1`.

**Not covered here.** The numerical value `L_D ≈ 3.29 σ₀` for `α = β = 0.05`: AN-08.16 proves
`L_D = 2 z σ₀` when `α = β` and `σ_D = σ₀`, but the bound `z₀.₉₅ ≈ 1.645` is not formalized.
The sampling distributions of `â`, `b̂` and `x₀` (normality, Student-t confidence and prediction
intervals, Fieller's interval), the variance of the intercept and the covariance of `â` and `b̂`,
estimating `σ` from residuals, weighted (heteroscedastic) and nonlinear calibration, blank
correction and additive interferences in standard addition, and Currie's determination limit
`L_Q`. The slope variance is the AN-04 formula, not a measure-theoretic `Var[b̂]`.

Catalogue id AN-08 (propositions AN-08.1 to AN-08.16).
-/

namespace Coelestis.Analytical

open Finset MeasureTheory ProbabilityTheory
open scoped NNReal

section LeastSquares

variable {ι : Type*} [Fintype ι]

/-- Mean `x̄ = (Σ xᵢ) / n` of a finite data set (`n = card ι`). -/
noncomputable def calMean (x : ι → ℝ) : ℝ := (∑ i, x i) / Fintype.card ι

/-- Sum of squared deviations `S_xx = Σ (xᵢ − x̄)²`. -/
noncomputable def calSxx (x : ι → ℝ) : ℝ := ∑ i, (x i - calMean x) ^ 2

/-- Sum of cross deviations `S_xy = Σ (xᵢ − x̄)(yᵢ − ȳ)`. -/
noncomputable def calSxy (x y : ι → ℝ) : ℝ := ∑ i, (x i - calMean x) * (y i - calMean y)

/-- Least-squares slope `b̂ = S_xy / S_xx` (the fitted sensitivity). -/
noncomputable def lsSlope (x y : ι → ℝ) : ℝ := calSxy x y / calSxx x

/-- Least-squares intercept `â = ȳ − b̂ x̄`. -/
noncomputable def lsIntercept (x y : ι → ℝ) : ℝ := calMean y - lsSlope x y * calMean x

/-- Residual sum of squares `Σ (yᵢ − (a + b xᵢ))²` of the line `y = a + b x`. -/
def rss (x y : ι → ℝ) (a b : ℝ) : ℝ := ∑ i, (y i - (a + b * x i)) ^ 2

/-- Weight `wᵢ = (xᵢ − x̄) / S_xx` of response `yᵢ` in the slope, `b̂ = Σ wᵢ yᵢ`. -/
noncomputable def slopeWeight (x : ι → ℝ) (i : ι) : ℝ := (x i - calMean x) / calSxx x

private lemma card_ne_zero_of (x : ι → ℝ) (hx : ∃ i j, x i ≠ x j) : (Fintype.card ι : ℝ) ≠ 0 := by
  obtain ⟨i, -, -⟩ := hx
  have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  exact_mod_cast this.ne'

private lemma sum_eq_card_mul_mean (x : ι → ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) :
    ∑ i, x i = Fintype.card ι * calMean x := by
  unfold calMean; field_simp

private lemma sum_sub_mean (x : ι → ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) :
    ∑ i, (x i - calMean x) = 0 := by
  rw [sum_sub_distrib, sum_eq_card_mul_mean x hn]; simp

/-- If two standards differ, `S_xx > 0`. -/
theorem calSxx_pos {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) : 0 < calSxx x := by
  obtain ⟨i, j, hij⟩ := hx
  have hnn : ∀ k ∈ (univ : Finset ι), 0 ≤ (x k - calMean x) ^ 2 := fun _ _ => sq_nonneg _
  rcases (sum_nonneg hnn).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 := (sum_eq_zero_iff_of_nonneg hnn).mp h.symm
    have hi := h0 i (mem_univ _)
    have hj := h0 j (mem_univ _)
    have : x i = x j := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hi
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hj
      linarith
    exact hij this

private lemma calSxy_eq_sum (x y : ι → ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) :
    calSxy x y = ∑ i, (x i - calMean x) * y i := by
  unfold calSxy
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, sum_sub_mean x hn, zero_mul, sub_zero]

/-- The slope is linear in the responses: `b̂ = Σ wᵢ yᵢ`. -/
theorem lsSlope_eq_sum_slopeWeight {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) :
    lsSlope x y = ∑ i, slopeWeight x i * y i := by
  unfold lsSlope slopeWeight
  rw [calSxy_eq_sum x y (card_ne_zero_of x hx), sum_div]
  refine sum_congr rfl fun i _ => by ring

private lemma calMean_add (y e : ι → ℝ) : calMean (fun i => y i + e i) = calMean y + calMean e := by
  unfold calMean; rw [sum_add_distrib, add_div]

private lemma calMean_affine (x : ι → ℝ) (a b : ℝ) (hn : (Fintype.card ι : ℝ) ≠ 0) :
    calMean (fun i => a + b * x i) = a + b * calMean x := by
  unfold calMean
  rw [sum_add_distrib, ← mul_sum]; simp; field_simp

/-- Normal equation `Σ rᵢ = 0` for the least-squares residuals. -/
private lemma sum_residual {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) :
    ∑ i, (y i - (lsIntercept x y + lsSlope x y * x i)) = 0 := by
  have hn := card_ne_zero_of x hx
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  rw [sum_eq_card_mul_mean y hn, sum_eq_card_mul_mean x hn]
  unfold lsIntercept; ring

private lemma sum_residual_mul {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) :
    ∑ i, (y i - (lsIntercept x y + lsSlope x y * x i)) * x i = 0 := by
  have hn := card_ne_zero_of x hx
  have hS := (calSxx_pos hx).ne'
  have h1 : ∀ i, (y i - (lsIntercept x y + lsSlope x y * x i)) * x i =
      (y i - (lsIntercept x y + lsSlope x y * x i)) * calMean x +
      ((x i - calMean x) * (y i - calMean y) - lsSlope x y * (x i - calMean x) ^ 2) := by
    intro i; simp only [lsIntercept]; ring
  simp_rw [h1]
  rw [sum_add_distrib, ← sum_mul, sum_residual hx, zero_mul, zero_add, sum_sub_distrib,
    ← mul_sum]
  change calSxy x y - lsSlope x y * calSxx x = 0
  unfold lsSlope; field_simp; ring

/-- **Decomposition of the residual sum of squares** about the least-squares line. -/
theorem rss_eq_rss_ls_add {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) (a b : ℝ) :
    rss x y a b = rss x y (lsIntercept x y) (lsSlope x y) +
      ∑ i, ((lsIntercept x y - a) + (lsSlope x y - b) * x i) ^ 2 := by
  unfold rss
  have hr := sum_residual hx y
  have hr2 := sum_residual_mul hx y
  set A := lsIntercept x y
  set B := lsSlope x y
  have h : ∀ i, (y i - (a + b * x i)) ^ 2 = (y i - (A + B * x i)) ^ 2 +
      ((A - a) + (B - b) * x i) ^ 2 + (2 * (A - a)) * (y i - (A + B * x i)) +
      (2 * (B - b)) * ((y i - (A + B * x i)) * x i) := by intro i; ring
  simp_rw [h, sum_add_distrib, ← mul_sum, hr, hr2]
  ring

/-- **AN-08.1 · The least-squares line minimises the residual sum of squares.** -/
theorem rss_ls_le {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) (a b : ℝ) :
    rss x y (lsIntercept x y) (lsSlope x y) ≤ rss x y a b := by
  rw [rss_eq_rss_ls_add hx y a b]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

/-- **AN-08.2 · The minimiser is unique**: every other line has a strictly larger residual
sum of squares. -/
theorem rss_ls_lt {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y : ι → ℝ) {a b : ℝ}
    (hab : (a, b) ≠ (lsIntercept x y, lsSlope x y)) :
    rss x y (lsIntercept x y) (lsSlope x y) < rss x y a b := by
  rw [rss_eq_rss_ls_add hx y a b]
  refine lt_add_of_pos_right _ ?_
  have hnn : ∀ k ∈ (univ : Finset ι),
      0 ≤ ((lsIntercept x y - a) + (lsSlope x y - b) * x k) ^ 2 := fun _ _ => sq_nonneg _
  rcases (sum_nonneg hnn).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 := (sum_eq_zero_iff_of_nonneg hnn).mp h.symm
    obtain ⟨i, j, hij⟩ := hx
    have hi := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (h0 i (mem_univ _))
    have hj := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (h0 j (mem_univ _))
    have hb : lsSlope x y - b = 0 := by
      have : (lsSlope x y - b) * (x i - x j) = 0 := by linear_combination hi - hj
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hij
    have ha : lsIntercept x y - a = 0 := by rw [hb, zero_mul, add_zero] at hi; exact hi
    exact hab (Prod.ext (sub_eq_zero.mp ha).symm (sub_eq_zero.mp hb).symm)

/-- **AN-08.3 · Exact data give back the slope**: for `yᵢ = a + b xᵢ`, `b̂ = b`. -/
theorem lsSlope_exact {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (a b : ℝ) :
    lsSlope x (fun i => a + b * x i) = b := by
  have hn := card_ne_zero_of x hx
  have hS := (calSxx_pos hx).ne'
  unfold lsSlope calSxy
  rw [calMean_affine x a b hn]
  have : ∀ i, (x i - calMean x) * (a + b * x i - (a + b * calMean x)) =
      b * (x i - calMean x) ^ 2 := by intro i; ring
  simp_rw [this, ← mul_sum]
  change b * calSxx x / calSxx x = b
  field_simp

/-- **AN-08.4 · Exact data give back the intercept**: for `yᵢ = a + b xᵢ`, `â = a`. -/
theorem lsIntercept_exact {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (a b : ℝ) :
    lsIntercept x (fun i => a + b * x i) = a := by
  unfold lsIntercept
  rw [lsSlope_exact hx, calMean_affine x a b (card_ne_zero_of x hx)]; ring

/-- The slope estimate is additive in the responses: `b̂(y + ε) = b̂(y) + b̂(ε)`. -/
theorem lsSlope_add {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y e : ι → ℝ) :
    lsSlope x (fun i => y i + e i) = lsSlope x y + lsSlope x e := by
  simp_rw [lsSlope_eq_sum_slopeWeight hx, mul_add, sum_add_distrib]

/-- The intercept estimate is additive in the responses: `â(y + ε) = â(y) + â(ε)`. -/
theorem lsIntercept_add {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (y e : ι → ℝ) :
    lsIntercept x (fun i => y i + e i) = lsIntercept x y + lsIntercept x e := by
  unfold lsIntercept; rw [lsSlope_add hx, calMean_add]; ring

/-- **AN-08.5 · The least-squares slope is unbiased**: with responses `a + b xᵢ + εᵢ` and
integrable mean-zero errors, `E[b̂] = b`. -/
theorem integral_lsSlope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (a b : ℝ) (ε : ι → Ω → ℝ)
    (hInt : ∀ i, Integrable (ε i) P) (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0) :
    ∫ ω, lsSlope x (fun i => a + b * x i + ε i ω) ∂P = b := by
  have h : ∀ ω, lsSlope x (fun i => a + b * x i + ε i ω) =
      b + ∑ i, slopeWeight x i * ε i ω := by
    intro ω
    rw [lsSlope_add hx (fun i => a + b * x i) (fun i => ε i ω), lsSlope_exact hx,
      lsSlope_eq_sum_slopeWeight hx]
  simp_rw [h]
  rw [integral_add (integrable_const b) (integrable_finsetSum _ fun i _ => (hInt i).const_mul _),
    integral_finsetSum _ fun i _ => (hInt i).const_mul _]
  simp [integral_const_mul, hMean]

/-- **AN-08.6 · The least-squares intercept is unbiased**: `E[â] = a` under the same
assumptions. -/
theorem integral_lsIntercept {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j) (a b : ℝ) (ε : ι → Ω → ℝ)
    (hInt : ∀ i, Integrable (ε i) P) (hMean : ∀ i, ∫ ω, ε i ω ∂P = 0) :
    ∫ ω, lsIntercept x (fun i => a + b * x i + ε i ω) ∂P = a := by
  have hn := card_ne_zero_of x hx
  have h : ∀ ω, lsIntercept x (fun i => a + b * x i + ε i ω) =
      a + ∑ i, ((Fintype.card ι : ℝ)⁻¹ - slopeWeight x i * calMean x) * ε i ω := by
    intro ω
    rw [lsIntercept_add hx (fun i => a + b * x i) (fun i => ε i ω), lsIntercept_exact hx]
    unfold lsIntercept
    rw [lsSlope_eq_sum_slopeWeight hx]
    simp only [calMean, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    rw [sum_div]
    congr 1; congr 1
    · refine sum_congr rfl fun i _ => by field_simp
    · refine sum_congr rfl fun i _ => by ring
  simp_rw [h]
  rw [integral_add (integrable_const a) (integrable_finsetSum _ fun i _ => (hInt i).const_mul _),
    integral_finsetSum _ fun i _ => (hInt i).const_mul _]
  simp [integral_const_mul, hMean]

open ChemPaperLib.AnalyticalChemistry.UncertaintyPropagation in
/-- **AN-08.7 · Slope variance `σ² / S_xx`** as the AN-04 propagated variance
`Σ (wᵢ σ)²` of `b̂ = Σ wᵢ yᵢ` for independent responses of common standard deviation `σ`. -/
theorem propagatedVariance_slopeWeight {n : ℕ} {x : Fin n → ℝ} (hx : ∃ i j, x i ≠ x j) (σ : ℝ) :
    propagatedVariance (slopeWeight x) (fun _ => σ) = σ ^ 2 / calSxx x := by
  have hS := (calSxx_pos hx).ne'
  rw [propagatedVariance_eq_sum_squares]
  unfold slopeWeight
  simp_rw [div_pow, ← sum_mul, ← sum_div]
  change calSxx x / calSxx x ^ 2 * σ ^ 2 = _
  field_simp

end LeastSquares

section InversePrediction

/-- Inverse prediction `x₀ = (y₀ − a) / b`: the amount read off the line `y = a + b x` for a
response `y₀`. -/
noncomputable def inversePrediction (a b y₀ : ℝ) : ℝ := (y₀ - a) / b

/-- **AN-08.8 · The inverse prediction lies on the line**: `a + b x₀ = y₀` for `b ≠ 0`. -/
theorem inversePrediction_spec {a b : ℝ} (hb : b ≠ 0) (y₀ : ℝ) :
    a + b * inversePrediction a b y₀ = y₀ := by
  unfold inversePrediction; field_simp; ring

/-- **AN-08.9 · Uniqueness of the inverse prediction**: an amount whose line value is `y₀`
is `(y₀ − a) / b`. -/
theorem eq_inversePrediction {a b x₀ y₀ : ℝ} (hb : b ≠ 0) (h : a + b * x₀ = y₀) :
    x₀ = inversePrediction a b y₀ := by
  unfold inversePrediction; rw [← h]; field_simp; ring

/-- **AN-08.10 · Calibration with exact data recovers the unknown**: inverse prediction
through the fitted line returns `x₀` for the response `a + b x₀`. -/
theorem inversePrediction_ls_exact {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∃ i j, x i ≠ x j)
    {a b : ℝ} (hb : b ≠ 0) (x₀ : ℝ) :
    inversePrediction (lsIntercept x (fun i => a + b * x i)) (lsSlope x (fun i => a + b * x i))
      (a + b * x₀) = x₀ := by
  rw [lsIntercept_exact hx, lsSlope_exact hx]
  exact (eq_inversePrediction hb rfl).symm

end InversePrediction

section StandardAddition

variable {ι : Type*} [Fintype ι]

/-- The standard-addition line has slope `k` (the matrix-affected sensitivity). -/
theorem standardAddition_slope {c : ι → ℝ} (hc : ∃ i j, c i ≠ c j) (k cₓ : ℝ) :
    lsSlope c (fun i => k * (cₓ + c i)) = k := by
  have := lsSlope_exact hc (k * cₓ) k
  simp_rw [mul_add]; exact this

/-- The standard-addition line has intercept `k cₓ`. -/
theorem standardAddition_intercept {c : ι → ℝ} (hc : ∃ i j, c i ≠ c j) (k cₓ : ℝ) :
    lsIntercept c (fun i => k * (cₓ + c i)) = k * cₓ := by
  have := lsIntercept_exact hc (k * cₓ) k
  simp_rw [mul_add]; exact this

/-- **AN-08.11 · Standard addition**: with responses `k (cₓ + cᵢ)` the intercept-to-slope
ratio of the fitted addition line is `cₓ`, for every sensitivity `k ≠ 0`. -/
theorem standardAddition_ratio {c : ι → ℝ} (hc : ∃ i j, c i ≠ c j) {k : ℝ} (hk : k ≠ 0)
    (cₓ : ℝ) :
    lsIntercept c (fun i => k * (cₓ + c i)) / lsSlope c (fun i => k * (cₓ + c i)) = cₓ := by
  rw [standardAddition_intercept hc, standardAddition_slope hc]; field_simp

/-- **AN-08.12 · Standard addition, x-intercept**: the addition line crosses zero response
at `−cₓ`. -/
theorem standardAddition_xIntercept {c : ι → ℝ} (hc : ∃ i j, c i ≠ c j) {k : ℝ} (hk : k ≠ 0)
    (cₓ : ℝ) :
    inversePrediction (lsIntercept c (fun i => k * (cₓ + c i)))
      (lsSlope c (fun i => k * (cₓ + c i))) 0 = -cₓ := by
  rw [standardAddition_intercept hc, standardAddition_slope hc]
  unfold inversePrediction; field_simp; ring

end StandardAddition

section Currie

/-- Standard normal distribution function `Φ(z) = P(Z ≤ z)`, `Z ~ N(0, 1)`. -/
noncomputable def stdNormalCDF (z : ℝ) : ℝ := cdf (gaussianReal 0 1) z

/-- Currie's critical level `L_C = z σ₀` (with `z = z₁₋α`). -/
def criticalLevel (z σ₀ : ℝ) : ℝ := z * σ₀

/-- Currie's detection limit `L_D = L_C + z σ_D` (with `z = z₁₋β`). -/
def detectionLimit (L_C z σ_D : ℝ) : ℝ := L_C + z * σ_D

private lemma gaussian_eq_map (μ : ℝ) (σ : ℝ≥0) :
    gaussianReal μ (σ ^ 2) = (gaussianReal 0 1).map (fun t => μ + (σ : ℝ) * t) := by
  have : (fun t : ℝ => μ + (σ : ℝ) * t) = (fun t => μ + t) ∘ (fun t => (σ : ℝ) * t) := rfl
  rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · ext; simp

/-- `Φ` is strictly increasing. -/
theorem stdNormalCDF_strictMono : StrictMono stdNormalCDF := by
  intro a b hab
  unfold stdNormalCDF
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ioc a b) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h0
    have := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h0
    rw [Real.volume_Ioc] at this
    simp at this; linarith
  rw [cdf_eq_real, cdf_eq_real, ← Set.Iic_union_Ioc_eq_Iic hab.le,
    measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  linarith

/-- `Φ` is continuous. -/
theorem continuous_stdNormalCDF : Continuous stdNormalCDF := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [continuous_iff_continuousAt]
  intro a
  have hmono : Monotone stdNormalCDF := monotone_cdf _
  have hsing := StieltjesFunction.measure_singleton (cdf (gaussianReal 0 1)) a
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at hsing
  have hleft : Function.leftLim stdNormalCDF a = stdNormalCDF a :=
    le_antisymm (hmono.leftLim_le le_rfl) hsing
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, hleft]
  exact ((cdf (gaussianReal 0 1)).rightLim_eq a).symm

/-- **AN-08.13 · The standard normal quantile exists and is unique**: for `0 < p < 1`
there is exactly one `z` with `Φ(z) = p`. -/
theorem existsUnique_stdNormalCDF_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! z, stdNormalCDF z = p := by
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually
    (gt_mem_nhds hp0)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually
    (lt_mem_nhds hp1)).exists
  obtain ⟨z, hz⟩ := intermediate_value_univ a b continuous_stdNormalCDF
    ⟨le_of_lt ha, le_of_lt hb⟩
  exact ⟨z, hz, fun w hw => stdNormalCDF_strictMono.injective (hw.trans hz.symm)⟩

/-- **AN-08.14 · Currie critical level**: if `Φ(z) = 1 − α`, a blank reading `N(0, σ₀²)`
exceeds `L_C = z σ₀` with probability `α`. -/
theorem falsePositive_eq {α z : ℝ} {σ₀ : ℝ≥0} (hσ : 0 < σ₀) (hz : stdNormalCDF z = 1 - α) :
    (gaussianReal 0 (σ₀ ^ 2)).real (Set.Ioi (criticalLevel z σ₀)) = α := by
  rw [gaussian_eq_map, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  have hpre : (fun t : ℝ => 0 + (σ₀ : ℝ) * t) ⁻¹' Set.Ioi (criticalLevel z σ₀) = Set.Ioi z := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioi, zero_add, criticalLevel]
    rw [mul_comm z]
    exact mul_lt_mul_iff_right₀ (by exact_mod_cast hσ)
  rw [hpre, ← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real]
  unfold stdNormalCDF at hz; rw [hz]; ring

/-- **AN-08.15 · Currie detection limit**: if `Φ(z) = 1 − β`, a reading `N(L_D, σ_D²)` with
`L_D = L_C + z σ_D` falls at or below `L_C` with probability `β`. -/
theorem falseNegative_eq {β z L_C : ℝ} {σ_D : ℝ≥0} (hσ : 0 < σ_D)
    (hz : stdNormalCDF z = 1 - β) :
    (gaussianReal (detectionLimit L_C z σ_D) (σ_D ^ 2)).real (Set.Iic L_C) = β := by
  rw [gaussian_eq_map, map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun t : ℝ => detectionLimit L_C z σ_D + (σ_D : ℝ) * t) ⁻¹' Set.Iic L_C =
      (fun t => -t) ⁻¹' Set.Ici z := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, detectionLimit]
    constructor
    · intro h'; nlinarith [show (0 : ℝ) < σ_D from hσ]
    · intro h'; nlinarith [show (0 : ℝ) < σ_D from hσ]
  rw [hpre, ← map_measureReal_apply (by fun_prop) measurableSet_Ici, gaussianReal_map_neg,
    neg_zero, ← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ]
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real]
  unfold stdNormalCDF at hz; rw [hz]; ring

/-- **AN-08.16 · Equal risks and constant σ**: with `z₁₋α = z₁₋β = z` and `σ_D = σ₀`,
`L_D = 2 z σ₀` (`≈ 3.29 σ₀` for `α = β = 0.05`; the numeric value is not formalized). -/
theorem detectionLimit_const_sigma (z σ₀ : ℝ) :
    detectionLimit (criticalLevel z σ₀) z σ₀ = 2 * z * σ₀ := by
  unfold detectionLimit criticalLevel; ring

end Currie

end Coelestis.Analytical
