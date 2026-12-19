/-
# Discrete Young and Cauchy–Schwarz for `ℓ²` sequences, in `ℝ≥0∞`

Two hypothesis-free `ℝ≥0∞` counterparts of estimates this project already has over `ℝ`:

* `tsum_mul_le_rpow_mul_rpow` — Cauchy–Schwarz, `∑ f·g ≤ ‖f‖₂‖g‖₂`;
* `rpow_tsum_sq_tsum_le` — discrete Young, `‖c ∗ b‖₂ ≤ ‖c‖₁‖b‖₂`.

**Why `ℝ≥0∞` versions are needed at all.** The `ℝ`-valued originals
(`AnalysisBase.DiscreteConvolution.discrete_young_l1_l2`,
`CylinderFourier.weighted_l1_le_latticeBracketConst_mul_l2`) both carry `Summable` hypotheses, while
every object P11 measures the density source with (`Vsum`, `varrho`, `gfun`, `Phisharp`, `Phiflat`) is
`ℝ≥0∞`-valued and **total** by design. Routing item 20 through the `ℝ` versions would mean a case
split on `gfun = ⊤` / `Phiflat = ⊤`, four degenerate branches, and `toReal`-conversions with a
finiteness side condition at every step. In `ℝ≥0∞` there is nothing to assume: a divergent sum is `⊤`
and the estimate is then trivially true.

**General-purpose, and staged for promotion.** Neither statement mentions Landau damping; both belong
beside `DiscreteConvolution.discrete_young_l1_l2` in `AnalysisBase`. The import of
`Base/GevreySymbol/MomentSum.lean` (for the three `ℝ≥0∞` devices it happens to carry) is a **placement
artifact** of the order these files were written in, not a real dependency; on promotion the devices
travel first and this file loses the import. See `_formalization/analysisbase_promotion_ledger.md`.
-/
import Mathlib
import LandauDamping.Base.GevreySymbol.MomentSum

open MeasureTheory
open scoped ENNReal

namespace LandauDamping

/-! ## Squaring against a monotone supremum -/

/-- `(⨆ g)² ≤ ⨆ g²` for a monotone family in `ℝ≥0∞`.

Proved without any continuity input: `ENNReal.iSup_mul` and `ENNReal.mul_iSup` are unconditional, so
`(⨆ g)² = ⨆_s ⨆_t g s · g t`, and monotonicity replaces the pair `(s,t)` by the single
index `s ⊔ t`.
That is the whole argument, and it is why no `Filter.Tendsto` reasoning appears. -/
theorem sq_iSup_le_iSup_sq {ι : Type*} [SemilatticeSup ι] {g : ι → ℝ≥0∞} (hg : Monotone g) :
    (⨆ i, g i) ^ 2 ≤ ⨆ i, (g i) ^ 2 := by
  rw [sq, ENNReal.iSup_mul]
  refine iSup_le fun s => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  calc g s * g t ≤ g (s ⊔ t) * g (s ⊔ t) :=
        mul_le_mul' (hg le_sup_left) (hg le_sup_right)
    _ = (g (s ⊔ t)) ^ 2 := (sq _).symm
    _ ≤ ⨆ u, (g u) ^ 2 := le_iSup (fun u => (g u) ^ 2) (s ⊔ t)

/-- `x^{1/2} ≤ y` and `x ≤ y²` are the same statement in `ℝ≥0∞`, in the direction this file uses. -/
theorem le_sq_of_rpow_half_le {x y : ℝ≥0∞} (h : x ^ ((1 : ℝ) / 2) ≤ y) : x ≤ y ^ 2 := by
  have hx : x = (x ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [hx]
  exact pow_le_pow_left' h 2

/-- The converse packaging: `x ≤ y²` gives `x^{1/2} ≤ y`. -/
theorem rpow_half_le_of_le_sq {x y : ℝ≥0∞} (h : x ≤ y ^ 2) : x ^ ((1 : ℝ) / 2) ≤ y := by
  refine le_trans (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)) (le_of_eq ?_)
  rw [← FieldTrace.enn_rpow_two, ← ENNReal.rpow_mul]
  norm_num

/-! ## Cauchy–Schwarz -/

/-- **Cauchy–Schwarz for `ℝ≥0∞`-valued sequences over a countable index**, hypothesis-free:

`∑ₖ f k · g k ≤ (∑ₖ f k²)^{1/2} · (∑ₖ g k²)^{1/2}`.

Mathlib's Hölder inequality `ENNReal.lintegral_mul_le_Lp_mul_Lq` at `p = q = 2` over
`Measure.count`, with `lintegral_count` translating each `∫⁻ ∂count` into a `∑'`. Measurability is
automatic on a countable space with measurable singletons. -/
theorem tsum_mul_le_rpow_mul_rpow {K : Type*} [MeasurableSpace K] [MeasurableSingletonClass K]
    [Countable K] (f g : K → ℝ≥0∞) :
    ∑' k : K, f k * g k
      ≤ (∑' k : K, f k ^ 2) ^ ((1 : ℝ) / 2) * (∑' k : K, g k ^ 2) ^ ((1 : ℝ) / 2) := by
  have hpq : Real.HolderConjugate 2 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure K) hpq
    (f := f) (g := g) (measurable_of_countable f).aemeasurable
    (measurable_of_countable g).aemeasurable
  simp only [Pi.mul_apply, FieldTrace.enn_rpow_two] at h
  rw [lintegral_count, lintegral_count, lintegral_count] at h
  simpa using h

/-! ## Discrete Young -/

/-- Shift invariance of the `ℓ²` mass. -/
theorem tsum_sq_sub_right {G : Type*} [AddCommGroup G] (b : G → ℝ≥0∞) (l : G) :
    ∑' k : G, (b (k - l)) ^ 2 = ∑' k : G, (b k) ^ 2 :=
  (Equiv.subRight l).tsum_eq (fun k => (b k) ^ 2)

/-- **Discrete Young `ℓ¹ ∗ ℓ² → ℓ²` in `ℝ≥0∞`**, over an arbitrary countable abelian group:

`(∑ₖ (∑ₗ c l · b (k − l))²)^{1/2} ≤ (∑ₗ c l) · (∑ₖ b k²)^{1/2}`.

**Hypothesis-free** — no summability, no measurability, no nonnegativity (all automatic in `ℝ≥0∞`).
Compare `AnalysisBase.DiscreteConvolution.discrete_young_l1_l2`, which is the same theorem over `ℝ`
with two `Summable` hypotheses and two nonnegativity hypotheses.

Route: the inner sum is a directed supremum over `Finset G` (`ENNReal.tsum_eq_iSup_sum`); squaring
passes into it by `sq_iSup_le_iSup_sq`; a finite outer sum exchanges with the supremum by
`ENNReal.finsetSum_iSup_of_monotone`; and for a **finite** inner sum the claim is the finite `ℓ²`
Minkowski inequality `FieldTrace.rpow_tsum_sq_finset_sum_le` together with shift invariance. -/
theorem rpow_tsum_sq_tsum_le {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [Countable G] (c b : G → ℝ≥0∞) :
    (∑' k : G, (∑' l : G, c l * b (k - l)) ^ 2) ^ ((1 : ℝ) / 2)
      ≤ (∑' l : G, c l) * (∑' k : G, b k ^ 2) ^ ((1 : ℝ) / 2) := by
  classical
  set B : ℝ≥0∞ := (∑' k : G, b k ^ 2) ^ ((1 : ℝ) / 2) with hB
  set A : ℝ≥0∞ := ∑' l : G, c l with hA
  -- the finite-inner-sum case, which is finite Minkowski plus shift invariance
  have hfin : ∀ s : Finset G,
      ∑' k : G, (∑ l ∈ s, c l * b (k - l)) ^ 2 ≤ (A * B) ^ 2 := by
    intro s
    refine le_sq_of_rpow_half_le ?_
    refine le_trans (FieldTrace.rpow_tsum_sq_finset_sum_le s (fun l k => c l * b (k - l))) ?_
    have hterm : ∀ l : G, (∑' k : G, (c l * b (k - l)) ^ 2) ^ ((1 : ℝ) / 2) = c l * B := by
      intro l
      rw [FieldTrace.rpow_tsum_sq_const_mul (c l) (fun k : G => b (k - l)), tsum_sq_sub_right b l,
        hB]
    calc ∑ l ∈ s, (∑' k : G, (c l * b (k - l)) ^ 2) ^ ((1 : ℝ) / 2)
        = ∑ l ∈ s, c l * B := Finset.sum_congr rfl fun l _ => hterm l
      _ = (∑ l ∈ s, c l) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ A * B := mul_le_mul' (ENNReal.sum_le_tsum s) le_rfl
  -- monotonicity of the partial sums, in the `Finset` index
  have hmono : ∀ k : G, Monotone (fun s : Finset G => ∑ l ∈ s, c l * b (k - l)) :=
    fun k s t hst => Finset.sum_le_sum_of_subset hst
  have hmonosq : ∀ k : G, Monotone (fun s : Finset G => (∑ l ∈ s, c l * b (k - l)) ^ 2) :=
    fun k s t hst => pow_le_pow_left' (hmono k hst) 2
  -- assemble
  refine rpow_half_le_of_le_sq ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  have hrw : ∀ k : G, (∑' l : G, c l * b (k - l)) ^ 2
      ≤ ⨆ s : Finset G, (∑ l ∈ s, c l * b (k - l)) ^ 2 := by
    intro k
    rw [ENNReal.tsum_eq_iSup_sum]
    exact sq_iSup_le_iSup_sq (hmono k)
  refine le_trans (Finset.sum_le_sum fun k _ => hrw k) ?_
  rw [ENNReal.finsetSum_iSup_of_monotone (fun k => hmonosq k)]
  refine iSup_le fun s => ?_
  exact le_trans (ENNReal.sum_le_tsum S) (hfin s)

end LandauDamping
