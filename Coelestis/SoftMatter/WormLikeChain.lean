import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# PS-10 · Worm-like chain (Kratky–Porod): mean-square end-to-end distance (proof)

Proofs of the statements in `CoelestisStatements/SoftMatter/WormLikeChain.lean`, under the same
names; see that file for the theory, the setting and what is not covered.

Proof sketch:
1. Inner integral, for `0 ≤ s ≤ L`: split `[0, L]` at `s'= s`. On `[0, s]` the integrand is
   `exp((s' − s)/P)`, on `[s, L]` it is `exp((s − s')/P)`; both are exponentials of affine
   functions, integrated by the fundamental theorem of calculus. The result is
   `2P − P e^{−s/P} − P e^{(s−L)/P}`.
2. Outer integral: an antiderivative of the inner result is
   `2 P s + P² e^{−s/P} − P² e^{(s−L)/P}`, whose increment over `[0, L]` is
   `2 P L − 2 P² (1 − e^{−L/P})`.
3. Bounds: with `x = L/P ≥ 0`, `⟨R²⟩ − L² = 2P² (e^{−x} − (1 − x + x²/2))`.
   `1 − x ≤ e^{−x}` gives `⟨R²⟩ ≥ 0`; `e^{−x} ≤ 1 − x + x²/2` (from
   `e^x ≥ 1 + x + x²/2 + x³/6` and `e^{−x} e^x = 1`) gives `⟨R²⟩ ≤ L²`.
4. Rod limit: for `0 ≤ x ≤ 1`, the Taylor bound `|e^{−x} − (1 − x + x²/2)| ≤ (2/9) x³`
   (Mathlib `Real.exp_bound`, `n = 3`) gives `|⟨R²⟩ − L²| ≤ (4/9)(L/P) L²` for `P ≥ L`; squeeze.
5. Coil limit: `⟨R²⟩ / (2PL) = 1 − P (1 − e^{−L/P}) / L`, and `P (1 − e^{−L/P}) → P` while
   `1/L → 0`.

Catalogue id PS-10 (propositions PS-10.1–PS-10.6).
-/

namespace Coelestis.SoftMatter

open Real Filter Topology

/-- The Kratky–Porod mean-square end-to-end distance of a worm-like chain of persistence length
`P` and contour length `L`: the double contour integral of the tangent correlation
`exp(−|s − s'|/P)` over `[0, L]²`. -/
noncomputable def wlcMeanSq (P L : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, ∫ s' in (0 : ℝ)..L, exp (-|s - s'| / P)

private lemma hasDerivAt_exp_lin (k d x : ℝ) :
    HasDerivAt (fun y => exp (k * y + d)) (exp (k * x + d) * k) x := by
  have h : HasDerivAt (fun y => k * y + d) (k * 1) x :=
    ((hasDerivAt_id' x).const_mul k).add_const d
  rw [mul_one] at h
  exact h.exp

private lemma integral_exp_lin (k d a b : ℝ) (hk : k ≠ 0) :
    ∫ x in a..b, exp (k * x + d) = (exp (k * b + d) - exp (k * a + d)) / k := by
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y => exp (k * y + d) / k) (exp (k * x + d)) x := by
    intro x _
    refine ((hasDerivAt_exp_lin k d x).div_const k).congr_deriv ?_
    rw [mul_div_assoc, div_self hk, mul_one]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  ring

/-- The inner contour integral of the tangent correlation, for `0 ≤ s ≤ L`. -/
private lemma inner_integral {P L s : ℝ} (hP : 0 < P) (hs0 : 0 ≤ s) (hsL : s ≤ L) :
    ∫ s' in (0 : ℝ)..L, exp (-|s - s'| / P) =
      2 * P - P * exp (-P⁻¹ * s + 0) - P * exp (P⁻¹ * s + -(L / P)) := by
  have hPne : P ≠ 0 := hP.ne'
  have hcont : Continuous (fun s' : ℝ => exp (-|s - s'| / P)) :=
    Real.continuous_exp.comp
      ((continuous_abs.comp (continuous_const.sub continuous_id)).neg.div_const P)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 s)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) s L)]
  have h1 : ∫ s' in (0 : ℝ)..s, exp (-|s - s'| / P) =
      ∫ s' in (0 : ℝ)..s, exp (P⁻¹ * s' + -(s / P)) := by
    refine intervalIntegral.integral_congr (fun s' hs' => ?_)
    rw [Set.uIcc_of_le hs0] at hs'
    show exp (-|s - s'| / P) = exp (P⁻¹ * s' + -(s / P))
    rw [abs_of_nonneg (sub_nonneg.mpr hs'.2)]
    congr 1
    ring
  have h2 : ∫ s' in s..L, exp (-|s - s'| / P) = ∫ s' in s..L, exp (-P⁻¹ * s' + s / P) := by
    refine intervalIntegral.integral_congr (fun s' hs' => ?_)
    rw [Set.uIcc_of_le hsL] at hs'
    show exp (-|s - s'| / P) = exp (-P⁻¹ * s' + s / P)
    rw [abs_of_nonpos (sub_nonpos.mpr hs'.1)]
    congr 1
    ring
  rw [h1, h2, integral_exp_lin _ _ _ _ (inv_ne_zero hPne),
    integral_exp_lin _ _ _ _ (neg_ne_zero.mpr (inv_ne_zero hPne))]
  have b1 : exp (P⁻¹ * s + -(s / P)) = 1 := by
    rw [show P⁻¹ * s + -(s / P) = 0 by ring, exp_zero]
  have b2 : exp (P⁻¹ * 0 + -(s / P)) = exp (-P⁻¹ * s + 0) := by
    congr 1
    ring
  have b3 : exp (-P⁻¹ * L + s / P) = exp (P⁻¹ * s + -(L / P)) := by
    congr 1
    ring
  have b4 : exp (-P⁻¹ * s + s / P) = 1 := by
    rw [show -P⁻¹ * s + s / P = 0 by ring, exp_zero]
  simp only [div_neg, div_inv_eq_mul]
  linear_combination P * b1 - P * b2 - P * b3 + P * b4

/-- **Kratky–Porod formula from the tangent correlation.** If the tangent correlation function
`corr s s' = ⟨t(s) · t(s')⟩` equals `exp(−|s − s'|/P)` on `[0, L]²` (persistence length `P > 0`,
contour length `L ≥ 0`), then its double integral, the mean-square end-to-end distance, is
`2 P L − 2 P² (1 − exp(−L/P))`. -/
theorem meanSq_of_tangentCorrelation {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L)
    (corr : ℝ → ℝ → ℝ)
    (hcorr : ∀ s ∈ Set.Icc 0 L, ∀ s' ∈ Set.Icc 0 L, corr s s' = exp (-|s - s'| / P)) :
    ∫ s in (0 : ℝ)..L, ∫ s' in (0 : ℝ)..L, corr s s' =
      2 * P * L - 2 * P ^ 2 * (1 - exp (-(L / P))) := by
  have hPne : P ≠ 0 := hP.ne'
  have hu : P * P⁻¹ = 1 := mul_inv_cancel₀ hPne
  have step : ∫ s in (0 : ℝ)..L, ∫ s' in (0 : ℝ)..L, corr s s' =
      ∫ s in (0 : ℝ)..L, (2 * P - P * exp (-P⁻¹ * s + 0) - P * exp (P⁻¹ * s + -(L / P))) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le hL] at hs
    show ∫ s' in (0 : ℝ)..L, corr s s' =
      2 * P - P * exp (-P⁻¹ * s + 0) - P * exp (P⁻¹ * s + -(L / P))
    rw [← inner_integral hP hs.1 hs.2]
    refine intervalIntegral.integral_congr (fun s' hs' => ?_)
    rw [Set.uIcc_of_le hL] at hs'
    exact hcorr s hs s' hs'
  rw [step]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L, HasDerivAt
      (fun s => 2 * P * s + P ^ 2 * exp (-P⁻¹ * s + 0) - P ^ 2 * exp (P⁻¹ * s + -(L / P)))
      (2 * P - P * exp (-P⁻¹ * x + 0) - P * exp (P⁻¹ * x + -(L / P))) x := by
    intro x _
    have h0 : HasDerivAt (fun s => 2 * P * s) (2 * P * 1) x :=
      (hasDerivAt_id' x).const_mul (2 * P)
    have h1 := (hasDerivAt_exp_lin (-P⁻¹) 0 x).const_mul (P ^ 2)
    have h2 := (hasDerivAt_exp_lin P⁻¹ (-(L / P)) x).const_mul (P ^ 2)
    have h : HasDerivAt
        (fun s => 2 * P * s + P ^ 2 * exp (-P⁻¹ * s + 0) - P ^ 2 * exp (P⁻¹ * s + -(L / P)))
        (2 * P * 1 + P ^ 2 * (exp (-P⁻¹ * x + 0) * -P⁻¹)
          - P ^ 2 * (exp (P⁻¹ * x + -(L / P)) * P⁻¹)) x :=
      (h0.add h1).sub h2
    refine h.congr_deriv ?_
    linear_combination (-(P * (exp (-P⁻¹ * x + 0) + exp (P⁻¹ * x + -(L / P))))) * hu
  have hint : IntervalIntegrable
      (fun s => 2 * P - P * exp (-P⁻¹ * s + 0) - P * exp (P⁻¹ * s + -(L / P)))
      MeasureTheory.volume 0 L := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  try dsimp only
  have a1 : exp (-P⁻¹ * L + 0) = exp (-(L / P)) := by
    congr 1
    ring
  have a2 : exp (P⁻¹ * L + -(L / P)) = 1 := by
    rw [show P⁻¹ * L + -(L / P) = 0 by ring, exp_zero]
  have a3 : exp (-P⁻¹ * 0 + 0) = 1 := by
    rw [show -P⁻¹ * 0 + 0 = (0 : ℝ) by ring, exp_zero]
  have a4 : exp (P⁻¹ * 0 + -(L / P)) = exp (-(L / P)) := by
    congr 1
    ring
  linear_combination P ^ 2 * a1 - P ^ 2 * a2 - P ^ 2 * a3 + P ^ 2 * a4

/-- **Worm-like chain, closed form.** `⟨R²⟩ = 2 P L − 2 P² (1 − exp(−L/P))` for `P > 0`, `L ≥ 0`. -/
theorem wlcMeanSq_eq {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L) :
    wlcMeanSq P L = 2 * P * L - 2 * P ^ 2 * (1 - exp (-(L / P))) :=
  meanSq_of_tangentCorrelation hP hL (fun s s' => exp (-|s - s'| / P)) (fun _ _ _ _ => rfl)

/-- `⟨R²⟩ − L² = 2P² (e^{−x} − (1 − x + x²/2))` with `x = L/P`. -/
private lemma wlcMeanSq_sub_sq {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L) :
    wlcMeanSq P L - L ^ 2 = 2 * P ^ 2 * (exp (-(L / P)) - (1 - L / P + (L / P) ^ 2 / 2)) := by
  have hu : P * P⁻¹ = 1 := mul_inv_cancel₀ hP.ne'
  rw [wlcMeanSq_eq hP hL]
  linear_combination (-2 * P * L + L ^ 2 * (1 + P * P⁻¹)) * hu

/-- `e^{−x} ≤ 1 − x + x²/2` for `x ≥ 0`. -/
private lemma exp_neg_le_quadratic {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have ha : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hb : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
  have h1 : 1 ≤ (1 - x + x ^ 2 / 2) * exp x := by
    have := mul_le_mul_of_nonneg_left ha hb
    nlinarith [pow_nonneg hx 3, pow_nonneg hx 4, pow_nonneg hx 5]
  have hF : 0 ≤ exp (-x) := (exp_pos _).le
  have hEF : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h2 := mul_le_mul_of_nonneg_left h1 hF
  have h3 : (1 - x + x ^ 2 / 2) * (exp (-x) * exp x) = 1 - x + x ^ 2 / 2 := by
    rw [hEF, mul_one]
  nlinarith [h2, h3]

/-- Third-order Taylor bound: `|e^{−x} − (1 − x + x²/2)| ≤ (2/9) x³` for `0 ≤ x ≤ 1`. -/
private lemma exp_neg_taylor {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |exp (-x) - (1 - x + x ^ 2 / 2)| ≤ 2 / 9 * x ^ 3 := by
  have h := Real.exp_bound (x := -x) (by rwa [abs_neg, abs_of_nonneg hx0]) (n := 3) (by norm_num)
  rw [abs_neg, abs_of_nonneg hx0] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

/-- The mean-square end-to-end distance of a worm-like chain is nonnegative. -/
theorem wlcMeanSq_nonneg {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L) : 0 ≤ wlcMeanSq P L := by
  have hu : P * P⁻¹ = 1 := mul_inv_cancel₀ hP.ne'
  have h1 := mul_le_mul_of_nonneg_left (one_sub_le_exp_neg (L / P)) (sq_nonneg P)
  have h2 : P ^ 2 * (L / P) = P * L := by linear_combination P * L * hu
  rw [wlcMeanSq_eq hP hL]
  nlinarith [h1, h2]

/-- The mean-square end-to-end distance never exceeds the square of the contour length:
`⟨R²⟩ ≤ L²`, with the rigid rod as the extreme case. -/
theorem wlcMeanSq_le_sq {P L : ℝ} (hP : 0 < P) (hL : 0 ≤ L) : wlcMeanSq P L ≤ L ^ 2 := by
  have hx : 0 ≤ L / P := div_nonneg hL hP.le
  have hid := wlcMeanSq_sub_sq hP hL
  have hb := exp_neg_le_quadratic hx
  have h := mul_le_mul_of_nonneg_left (sub_nonpos.mpr hb) (by positivity : (0 : ℝ) ≤ 2 * P ^ 2)
  nlinarith [hid, h]

/-- For `P ≥ L > 0`: `|⟨R²⟩ − L²| ≤ (4/9)(L/P) L²`. -/
private lemma wlcMeanSq_rod_bound {P L : ℝ} (hL : 0 < L) (hLP : L ≤ P) :
    |wlcMeanSq P L - L ^ 2| ≤ 4 / 9 * (L / P) * L ^ 2 := by
  have hP : 0 < P := hL.trans_le hLP
  have hu : P * P⁻¹ = 1 := mul_inv_cancel₀ hP.ne'
  have hx0 : 0 ≤ L / P := div_nonneg hL.le hP.le
  have hx1 : L / P ≤ 1 := (div_le_one₀ hP).mpr hLP
  have htay := exp_neg_taylor hx0 hx1
  have hcube : 2 * P ^ 2 * (2 / 9 * (L / P) ^ 3) = 4 / 9 * (L / P) * L ^ 2 := by
    linear_combination 4 / 9 * L ^ 3 * P⁻¹ * (P * P⁻¹ + 1) * hu
  rw [wlcMeanSq_sub_sq hP hL.le, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * P ^ 2),
    ← hcube]
  exact mul_le_mul_of_nonneg_left htay (by positivity)

/-- **Rod limit.** At fixed contour length `L > 0`, `⟨R²⟩ / L² → 1` as the persistence length
`P → ∞` (equivalently `L / P → 0`): a stiff chain behaves as a rigid rod. -/
theorem wlcMeanSq_rod_limit {L : ℝ} (hL : 0 < L) :
    Tendsto (fun P => wlcMeanSq P L / L ^ 2) atTop (𝓝 1) := by
  have hL2 : 0 < L ^ 2 := pow_pos hL 2
  have hx : Tendsto (fun P : ℝ => L / P) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlow : Tendsto (fun P : ℝ => 1 - 4 / 9 * (L / P)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
      (hx.const_mul (4 / 9))
    rw [mul_zero, sub_zero] at h
    exact h
  have hup : Tendsto (fun P : ℝ => 1 + 4 / 9 * (L / P)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add
      (hx.const_mul (4 / 9))
    rw [mul_zero, add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_ge_atTop L] with P hP
    rw [le_div_iff₀ hL2]
    nlinarith [(abs_le.mp (wlcMeanSq_rod_bound hL hP)).1]
  · filter_upwards [eventually_ge_atTop L] with P hP
    rw [div_le_iff₀ hL2]
    nlinarith [(abs_le.mp (wlcMeanSq_rod_bound hL hP)).2]

/-- **Coil limit.** At fixed persistence length `P > 0`, `⟨R²⟩ / (2 P L) → 1` as the contour
length `L → ∞`: a long chain is a random coil with Kuhn length `2 P`. -/
theorem wlcMeanSq_coil_limit {P : ℝ} (hP : 0 < P) :
    Tendsto (fun L => wlcMeanSq P L / (2 * P * L)) atTop (𝓝 1) := by
  have he : Tendsto (fun L : ℝ => exp (-(L / P))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const hP)
  have hlim : Tendsto (fun L : ℝ => 1 - P * (1 - exp (-(L / P))) * L⁻¹) atTop
      (𝓝 (1 - P * (1 - 0) * 0)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul (tendsto_const_nhds.sub he)).mul
      tendsto_inv_atTop_zero)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hv : L * L⁻¹ = 1 := mul_inv_cancel₀ hL.ne'
  rw [wlcMeanSq_eq hP hL.le, eq_div_iff (mul_pos (mul_pos two_pos hP) hL).ne']
  linear_combination (-(2 * P ^ 2 * (1 - exp (-(L / P))))) * hv

end Coelestis.SoftMatter
