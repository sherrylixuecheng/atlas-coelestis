import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# A weighted `L²` bound plus a Lipschitz bound gives a pointwise decay rate

One scalar real-analysis fact, with no PDE, no Fourier and no equation in it. Let `h : ℝ → ℝ` be
nonnegative and `M`-Lipschitz on the forward half-line, and suppose the weighted tail bound

    ∫_{(0,∞)} w(τ) · h(τ)² dτ ≤ A²

holds for a weight `w` that is positive and nondecreasing on `[0,∞)`. Then `h` decays pointwise at
the rate `w(t)^{-1/3}`:

    h(t) ≤ (8MA²/w(t))^{1/3}     for all t ≥ 0 .

`lipschitz_tail_decay_weighted` is that statement, `lipschitz_tail_decay_weighted'` is its form
with the weight replaced by any positive lower bound `B ≤ w t` (so that a consumer whose weight is
a *product* can distribute the `-1/3` power across the factors once and for all), and
`lipschitz_tail_decay` is the special case `w τ = (1 + τ²)^b`,

    h(t) ≤ (8MA²)^{1/3} · (1 + t²)^{-b/3}     for all t ≥ 0 ,

which is the form the Landau-damping paper layer consumes.

## The mechanism, and where the `1/3` comes from

A weighted `L²` bound alone controls no pointwise value; a Lipschitz bound alone gives no decay.
Together they do: if `h(t) = c > 0` then `h ≥ c/2` on the whole interval `[t, t + c/(2M)]`, whose
length is itself proportional to `c`, so the integral sees a bump of height `c²/4`, width
`c/(2M)` and weight at least `w(t)` (this is the only place monotonicity of `w` is used). That is
`w(t) c³/(8M) ≤ A²`. The cube is the source of the exponent `1/3`, and it is sharp for this
argument: the bump's *height* contributes two powers of `c` and its *width* one more.

## Why `w` must be monotone, and what the two degenerate branches need

Monotonicity is what lets the weight at the *evaluation* point `t` be pulled out of an integral
over the interval `[t, t+δ]` to the right of it. It is not a technical convenience: for a weight
that decays the conclusion is false, since the tail integral then sees almost nothing of a bump
sitting far out.

The `M = 0` branch is a genuinely separate argument and is where **positivity** of `w` (rather
than monotonicity) is spent: `h` is then constant on `[0,∞)`, and a positive constant has
infinite weighted mass, because `w ≥ w(0) > 0` there and `volume (Ioi 0) = ⊤`. So `h ≡ 0`.

## `∫⁻`, not `∫`

The hypothesis is a lower Lebesgue integral. With the Bochner integral the statement would be
**vacuous**, not merely weaker: `∫` returns the junk value `0` on a non-integrable function, so
`∫ … ≤ A²` would hold for every `h` whose weighted square fails to be integrable — including
every nonzero constant, which the conclusion then contradicts. The `∫⁻` form has no junk branch
and is also the shape in which such bounds are produced (a supremum of `ℝ≥0∞`-valued
dissipation-type quantities).

## Interval and regime

Everything is on the closed forward half-line `[0,∞)`: the Lipschitz hypothesis is imposed only
for nonnegative arguments, the weight hypotheses only there, and the conclusion is asserted only
there. No hypothesis constrains `h` or `w` on `(-∞,0)`. In `lipschitz_tail_decay` the weight
exponent `b` is any positive real.
-/

namespace FunctionSpaces

open MeasureTheory Set

/-- **A weighted `L²` tail bound plus a Lipschitz bound is a pointwise decay rate**, at a general
weight.

`h ≥ 0`, `M`-Lipschitz on `[0,∞)`, with `w` positive and nondecreasing on `[0,∞)` and
`∫⁻_{(0,∞)} w(τ) h(τ)² ≤ A²`, satisfies

    h(t) ≤ (8MA²/w(t))^{1/3}     for every t ≥ 0 .

Monotonicity of `w` is what lets `w(t)` be pulled out of the integral over the bump interval
`[t, t+c/(2M)]`; positivity of `w` is what forces `h ≡ 0` in the degenerate case `M = 0`. -/
theorem lipschitz_tail_decay_weighted {h w : ℝ → ℝ} {M A : ℝ} (hM : 0 ≤ M)
    (hw0 : ∀ τ : ℝ, 0 ≤ τ → 0 < w τ)
    (hwmono : ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → w τ ≤ w τ')
    (hnn : ∀ t, 0 ≤ h t)
    (hlip : ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' → |h t - h t'| ≤ M * |t - t'|)
    (hint : (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (w τ * h τ ^ 2))
      ≤ ENNReal.ofReal (A ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    h t ≤ (8 * M * A ^ 2 / w t) ^ ((1 : ℝ) / 3) := by
  set c : ℝ := h t with hc
  have hc0 : 0 ≤ c := hnn t
  have hwt : 0 < w t := hw0 t ht
  have hnum : (0 : ℝ) ≤ 8 * M * A ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hM) (sq_nonneg A)
  have hbase : (0 : ℝ) ≤ 8 * M * A ^ 2 / w t := div_nonneg hnum hwt.le
  have hrhs0 : (0 : ℝ) ≤ (8 * M * A ^ 2 / w t) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hbase _
  rcases eq_or_lt_of_le hc0 with hczero | hcpos
  · simpa [← hczero] using hrhs0
  -- `M = 0` forces `h ≡ c` on `[0,∞)`, and a positive constant has infinite weighted mass
  -- because `w ≥ w 0 > 0` there and `volume (Ioi 0) = ⊤`.
  rcases eq_or_lt_of_le hM with hMzero | hMpos
  · exfalso
    have hconst : ∀ τ : ℝ, 0 ≤ τ → c ≤ h τ := by
      intro τ hτ
      have hb := hlip t τ ht hτ
      rw [← hMzero] at hb
      simp only [zero_mul] at hb
      have h2 : c - h τ = 0 := abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
      linarith
    have hw00 : 0 < w 0 := hw0 0 le_rfl
    have hlow : ∀ τ ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (w 0 * c ^ 2) ≤ ENNReal.ofReal (w τ * h τ ^ 2) := by
      intro τ hτ
      refine ENNReal.ofReal_le_ofReal ?_
      have hτ0 : (0 : ℝ) ≤ τ := le_of_lt hτ
      have hwτ : w 0 ≤ w τ := hwmono 0 τ le_rfl hτ0
      have hsq : c ^ 2 ≤ h τ ^ 2 := by nlinarith [hconst τ hτ0, hnn τ]
      calc w 0 * c ^ 2 ≤ w 0 * h τ ^ 2 := mul_le_mul_of_nonneg_left hsq hw00.le
        _ ≤ w τ * h τ ^ 2 := mul_le_mul_of_nonneg_right hwτ (sq_nonneg _)
    have hbig : (∫⁻ _τ in Ioi (0 : ℝ), ENNReal.ofReal (w 0 * c ^ 2))
        ≤ ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (w τ * h τ ^ 2) :=
      setLIntegral_mono' measurableSet_Ioi hlow
    rw [setLIntegral_const, Real.volume_Ioi] at hbig
    have hne : ENNReal.ofReal (w 0 * c ^ 2) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos hw00 (pow_pos hcpos 2)
    rw [ENNReal.mul_top hne] at hbig
    exact absurd (le_antisymm (le_trans hbig hint) le_top) (by simp)
  -- `M > 0`: the bump argument.
  set δ : ℝ := c / (2 * M) with hδ
  have hδpos : 0 < δ := by positivity
  have hhalf : ∀ τ ∈ Ioc t (t + δ), c / 2 ≤ h τ := by
    intro τ hτ
    have hτ0 : (0 : ℝ) ≤ τ := le_trans ht (le_of_lt hτ.1)
    have hd : |t - τ| ≤ δ := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [hτ.1] : (0:ℝ) ≤ τ - t)]
      linarith [hτ.2]
    have hbd : |c - h τ| ≤ M * δ := le_trans (hlip t τ ht hτ0) (by nlinarith)
    have hMd : M * δ = c / 2 := by rw [hδ]; field_simp
    rw [hMd] at hbd
    have := abs_le.mp hbd
    linarith [this.2]
  have hweight : ∀ τ ∈ Ioc t (t + δ),
      ENNReal.ofReal (w t * (c / 2) ^ 2) ≤ ENNReal.ofReal (w τ * h τ ^ 2) := by
    intro τ hτ
    refine ENNReal.ofReal_le_ofReal ?_
    have hτt : t ≤ τ := le_of_lt hτ.1
    have hwm : w t ≤ w τ := hwmono t τ ht hτt
    have hhm : (c / 2) ^ 2 ≤ h τ ^ 2 := by
      have := hhalf τ hτ
      nlinarith [hnn τ]
    calc w t * (c / 2) ^ 2 ≤ w t * h τ ^ 2 := mul_le_mul_of_nonneg_left hhm hwt.le
      _ ≤ w τ * h τ ^ 2 := mul_le_mul_of_nonneg_right hwm (sq_nonneg _)
  have hsub : Ioc t (t + δ) ⊆ Ioi (0 : ℝ) := by
    intro τ hτ
    exact lt_of_le_of_lt ht hτ.1
  have hchain : ENNReal.ofReal (w t * (c / 2) ^ 2) * ENNReal.ofReal δ
      ≤ ENNReal.ofReal (A ^ 2) := by
    have h1 : (∫⁻ _τ in Ioc t (t + δ), ENNReal.ofReal (w t * (c / 2) ^ 2))
        ≤ ∫⁻ τ in Ioc t (t + δ), ENNReal.ofReal (w τ * h τ ^ 2) :=
      setLIntegral_mono' measurableSet_Ioc hweight
    have h2 : (∫⁻ τ in Ioc t (t + δ), ENNReal.ofReal (w τ * h τ ^ 2))
        ≤ ∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (w τ * h τ ^ 2) :=
      lintegral_mono_set hsub
    rw [setLIntegral_const, Real.volume_Ioc] at h1
    have hlen : t + δ - t = δ := by ring
    rw [hlen] at h1
    exact le_trans (le_trans h1 h2) hint
  -- turn the `ℝ≥0∞` bound into a real one, then take cube roots
  have hreal : w t * (c / 2) ^ 2 * δ ≤ A ^ 2 := by
    rw [← ENNReal.ofReal_mul (by positivity)] at hchain
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
  have hcube : w t * c ^ 3 ≤ 8 * M * A ^ 2 := by
    have hexp : w t * (c / 2) ^ 2 * δ = (w t * c ^ 3) / (8 * M) := by
      rw [hδ]
      field_simp
      ring
    rw [hexp] at hreal
    rw [div_le_iff₀ (by positivity)] at hreal
    nlinarith [hreal]
  have hc3 : c ^ 3 ≤ 8 * M * A ^ 2 / w t := by
    rw [le_div_iff₀ hwt]
    nlinarith [hcube]
  have hcubert : c = (c ^ 3) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hc0]
    norm_num
  calc c = (c ^ 3) ^ ((1 : ℝ) / 3) := hcubert
    _ ≤ (8 * M * A ^ 2 / w t) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) hc3 (by norm_num)

/-- **The weighted rate against a lower bound on the weight.**

Same hypotheses as `lipschitz_tail_decay_weighted`, but the conclusion is stated at any positive
`B ≤ w t`:

    h(t) ≤ (8MA²)^{1/3} · B^{-1/3} .

The point is to hand a consumer whose weight is a *product of factors* the `-1/3` power already
detached from the constant, so that the distribution of that power across the factors is done once
here rather than inside the consumer's statement. -/
theorem lipschitz_tail_decay_weighted' {h w : ℝ → ℝ} {M A B : ℝ} (hM : 0 ≤ M)
    (hw0 : ∀ τ : ℝ, 0 ≤ τ → 0 < w τ)
    (hwmono : ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → w τ ≤ w τ')
    (hnn : ∀ t, 0 ≤ h t)
    (hlip : ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' → |h t - h t'| ≤ M * |t - t'|)
    (hint : (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal (w τ * h τ ^ 2))
      ≤ ENNReal.ofReal (A ^ 2))
    {t : ℝ} (ht : 0 ≤ t) (hB : B ≤ w t) (hB0 : 0 < B) :
    h t ≤ (8 * M * A ^ 2) ^ ((1 : ℝ) / 3) * B ^ (-(1 : ℝ) / 3) := by
  have hnum : (0 : ℝ) ≤ 8 * M * A ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hM) (sq_nonneg A)
  have hwt : 0 < w t := hw0 t ht
  have h1 : h t ≤ (8 * M * A ^ 2 / w t) ^ ((1 : ℝ) / 3) :=
    lipschitz_tail_decay_weighted hM hw0 hwmono hnn hlip hint ht
  have h2 : 8 * M * A ^ 2 / w t ≤ 8 * M * A ^ 2 / B :=
    div_le_div_of_nonneg_left hnum hB0 hB
  have h3 : (8 * M * A ^ 2 / w t) ^ ((1 : ℝ) / 3)
      ≤ (8 * M * A ^ 2 / B) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (div_nonneg hnum hwt.le) h2 (by norm_num)
  have h4 : (8 * M * A ^ 2 / B) ^ ((1 : ℝ) / 3)
      = (8 * M * A ^ 2) ^ ((1 : ℝ) / 3) * B ^ (-(1 : ℝ) / 3) := by
    rw [Real.div_rpow hnum hB0.le, div_eq_mul_inv, ← Real.rpow_neg hB0.le]
    congr 2
    ring
  linarith [h1, h3, h4.le, h4.ge]

/-- **A weighted `L²` tail bound plus a Lipschitz bound is a pointwise decay rate**, at the
Japanese-bracket weight `(1 + τ²)^b`.

`h ≥ 0`, `M`-Lipschitz on `[0,∞)`, with `∫⁻_{(0,∞)} (1+τ²)^b h(τ)² ≤ A²`, satisfies

    h(t) ≤ (8MA²)^{1/3} (1 + t²)^{-b/3}     for every t ≥ 0 .

A corollary of `lipschitz_tail_decay_weighted` at `w τ := (1 + τ²)^b`, whose two weight
hypotheses are `Real.rpow_pos_of_pos` and `Real.rpow_le_rpow` (the latter is where `0 < b` is
spent — the weighted form needs no exponent hypothesis at all). -/
theorem lipschitz_tail_decay {h : ℝ → ℝ} {M A b : ℝ} (hb : 0 < b) (hM : 0 ≤ M)
    (hnn : ∀ t, 0 ≤ h t)
    (hlip : ∀ t t' : ℝ, 0 ≤ t → 0 ≤ t' → |h t - h t'| ≤ M * |t - t'|)
    (hint : (∫⁻ τ in Ioi (0 : ℝ), ENNReal.ofReal ((1 + τ ^ 2) ^ b * h τ ^ 2))
      ≤ ENNReal.ofReal (A ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    h t ≤ (8 * M * A ^ 2) ^ ((1 : ℝ) / 3) * (1 + t ^ 2) ^ (-b / 3) := by
  have hnum : (0 : ℝ) ≤ 8 * M * A ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hM) (sq_nonneg A)
  have hXpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hw0 : ∀ τ : ℝ, 0 ≤ τ → 0 < (1 + τ ^ 2) ^ b := fun τ _ =>
    Real.rpow_pos_of_pos (by positivity) _
  have hwmono : ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → (1 + τ ^ 2) ^ b ≤ (1 + τ' ^ 2) ^ b := by
    intro τ τ' hτ hττ'
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) hb.le
  have h1 : h t ≤ (8 * M * A ^ 2 / (1 + t ^ 2) ^ b) ^ ((1 : ℝ) / 3) :=
    lipschitz_tail_decay_weighted (w := fun τ => (1 + τ ^ 2) ^ b) hM hw0 hwmono hnn hlip hint ht
  have hXb : (0 : ℝ) ≤ (1 + t ^ 2) ^ b := (Real.rpow_pos_of_pos hXpos b).le
  have h2 : (8 * M * A ^ 2 / (1 + t ^ 2) ^ b) ^ ((1 : ℝ) / 3)
      = (8 * M * A ^ 2) ^ ((1 : ℝ) / 3) * (1 + t ^ 2) ^ (-b / 3) := by
    rw [Real.div_rpow hnum hXb, div_eq_mul_inv, ← Real.rpow_neg hXb,
      ← Real.rpow_mul hXpos.le]
    congr 2
    ring
  linarith [h1, h2.le, h2.ge]

end FunctionSpaces
