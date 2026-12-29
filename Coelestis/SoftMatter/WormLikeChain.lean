import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Coelestis.SoftMatter.FreelyJointedChain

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

Catalogue id PS-10 (propositions PS-10.1–PS-10.10).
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

/-- Under `b → 0⁺` with `b/(1 − c) → P > 0`, eventually `0 < 1 − c` and `1 − c = b / (b/(1 − c))`;
hence `c → 1`. -/
private lemma continuum_c_tendsto {ι : Type*} {l : Filter ι} {P : ℝ} (hP : 0 < P)
    (b c : ι → ℝ) (hbpos : ∀ᶠ n in l, 0 < b n) (hb : Tendsto b l (𝓝 0))
    (hPlim : Tendsto (fun n => b n / (1 - c n)) l (𝓝 P)) :
    (∀ᶠ n in l, 0 < 1 - c n) ∧ Tendsto c l (𝓝 1) := by
  have hqpos : ∀ᶠ n in l, 0 < b n / (1 - c n) := hPlim.eventually (lt_mem_nhds hP)
  have hpos : ∀ᶠ n in l, 0 < 1 - c n := by
    filter_upwards [hqpos, hbpos] with n hq hbn
    by_contra hneg
    push Not at hneg
    have : b n / (1 - c n) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hbn.le hneg
    linarith
  refine ⟨hpos, ?_⟩
  have h1 : Tendsto (fun n => b n / (b n / (1 - c n))) l (𝓝 (0 / P)) := hb.div hPlim hP.ne'
  rw [zero_div] at h1
  have h2 : Tendsto (fun n => 1 - c n) l (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [hpos, hbpos] with n hn hbn
    field_simp
  have h3 : Tendsto (fun n => 1 - (1 - c n)) l (𝓝 (1 - 0)) := tendsto_const_nhds.sub h2
  simpa using h3

/-- `⌊s/b⌋ b → s` as `b → 0⁺` (for `s ≥ 0`). -/
private lemma floor_mul_tendsto {ι : Type*} {l : Filter ι} {s : ℝ} (hs : 0 ≤ s)
    (b : ι → ℝ) (hbpos : ∀ᶠ n in l, 0 < b n) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun n => (⌊s / b n⌋₊ : ℝ) * b n) l (𝓝 s) := by
  have hlow : Tendsto (fun n => s - b n) l (𝓝 s) := by
    simpa using (tendsto_const_nhds (x := s)).sub hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hbpos] with n hbn
    have h := Nat.lt_floor_add_one (s / b n)
    rw [div_lt_iff₀ hbn] at h
    linarith
  · filter_upwards [hbpos] with n hbn
    have h := Nat.floor_le (div_nonneg hs hbn.le)
    rwa [le_div_iff₀ hbn] at h

/-- **Tangent correlation of the worm-like chain from the freely rotating chain.** Take freely
rotating chains with bond length `b → 0⁺` and bond-angle cosine `c` such that
`b/(1 − c) → P > 0` (fixed persistence length). The tangent correlation `c^k` of PS-07
(`⟨rᵢ · rⱼ⟩ = b² c^|i−j|`), at the bond separation `k = ⌊s/b⌋` corresponding to contour
separation `s ≥ 0`, tends to `exp(−s/P)`. -/
theorem freelyRotating_tangentCorrelation_limit {ι : Type*} {l : Filter ι} {P s : ℝ}
    (hP : 0 < P) (hs : 0 ≤ s) (b c : ι → ℝ) (hbpos : ∀ᶠ n in l, 0 < b n)
    (hb : Tendsto b l (𝓝 0)) (hPlim : Tendsto (fun n => b n / (1 - c n)) l (𝓝 P)) :
    Tendsto (fun n => c n ^ ⌊s / b n⌋₊) l (𝓝 (exp (-s / P))) := by
  obtain ⟨hpos, hc1⟩ := continuum_c_tendsto hP b c hbpos hb hPlim
  -- slope of log at 1
  have hslope : Tendsto (fun n => (c n - 1)⁻¹ * Real.log (c n)) l (𝓝 1) := by
    have hd : Tendsto (slope Real.log 1) (𝓝[≠] 1) (𝓝 1) := by
      have := (Real.hasDerivAt_log one_ne_zero)
      rw [hasDerivAt_iff_tendsto_slope] at this
      simpa using this
    have hc1' : Tendsto c l (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hc1, ?_⟩
      filter_upwards [hpos] with n hn
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h; rw [h] at hn; simp at hn
    refine (hd.comp hc1').congr' (Eventually.of_forall fun n => ?_)
    simp [slope_def_field, div_eq_inv_mul]
  have hratio : Tendsto (fun n => (c n - 1) / b n) l (𝓝 (-1 / P)) := by
    have h : Tendsto (fun n => (-1 : ℝ) / (b n / (1 - c n))) l (𝓝 (-1 / P)) :=
      tendsto_const_nhds.div hPlim hP.ne'
    refine h.congr' ?_
    filter_upwards [hpos, hbpos] with n hn hbn
    field_simp
    ring
  have hexpo : Tendsto (fun n => (⌊s / b n⌋₊ : ℝ) * b n * ((c n - 1)⁻¹ * Real.log (c n)) *
      ((c n - 1) / b n)) l (𝓝 (s * 1 * (-1 / P))) :=
    ((floor_mul_tendsto hs b hbpos hb).mul hslope).mul hratio
  have hexp := (Real.continuous_exp.tendsto _).comp hexpo
  have hval : s * 1 * (-1 / P) = -s / P := by ring
  rw [hval] at hexp
  refine hexp.congr' ?_
  have hcpos : ∀ᶠ n in l, 0 < c n := hc1.eventually (lt_mem_nhds one_pos)
  filter_upwards [hpos, hbpos, hcpos] with n hn hbn hcn
  have hc1n : c n - 1 ≠ 0 := by linarith
  simp only [Function.comp_apply]
  have : (⌊s / b n⌋₊ : ℝ) * b n * ((c n - 1)⁻¹ * Real.log (c n)) * ((c n - 1) / b n) =
      (⌊s / b n⌋₊ : ℝ) * Real.log (c n) := by
    field_simp
  rw [this, Real.exp_natCast_mul, Real.exp_log hcn]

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
  obtain ⟨hpos, hc1⟩ := continuum_c_tendsto hP b c hbpos hb hPlim
  have hNb := floor_mul_tendsto hL b hbpos hb
  have hcN := freelyRotating_tangentCorrelation_limit hP hL b c hbpos hb hPlim
  have hlim : Tendsto (fun n => (⌊L / b n⌋₊ : ℝ) * b n * (b n / (1 - c n)) * (1 + c n) -
      2 * c n * (b n / (1 - c n)) ^ 2 * (1 - c n ^ ⌊L / b n⌋₊)) l
      (𝓝 (L * P * (1 + 1) - 2 * 1 * P ^ 2 * (1 - exp (-L / P)))) :=
    ((hNb.mul hPlim).mul (tendsto_const_nhds.add hc1)).sub
      (((tendsto_const_nhds.mul hc1).mul (hPlim.pow 2)).mul (tendsto_const_nhds.sub hcN))
  rw [wlcMeanSq_eq hP hL]
  have hval : L * P * (1 + 1) - 2 * 1 * P ^ 2 * (1 - exp (-L / P)) =
      2 * P * L - 2 * P ^ 2 * (1 - exp (-(L / P))) := by
    rw [neg_div]; ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with n hn
  field_simp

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
  obtain ⟨hpos, -⟩ := continuum_c_tendsto hP b c hbpos hb hPlim
  refine (freelyRotating_meanSq_formula_limit hP hL b c hbpos hb hPlim).congr' ?_
  filter_upwards [hpos, hlaw] with n hn hlawn
  rw [freelyRotating_meanSq (r n) (b n) (c n) (by linarith) hlawn.1 hlawn.2]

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
  have h := freelyRotating_meanSq_continuum_limit (μ := μ) hP hL b (fun n => Real.cos (θ n))
    hbpos hb hPlim (fun n (i : Fin ⌊L / b n⌋₊) => r n i)
    (hmodel.mono fun n hn => ⟨fun i j => (freelyRotating_correlation hn i j).1,
      fun i j => (freelyRotating_correlation hn i j).2⟩)
  refine h.congr fun n => ?_
  congr 1
  funext ω
  rw [Fin.sum_univ_eq_sum_range (fun i => r n i ω)]

end Coelestis.SoftMatter
