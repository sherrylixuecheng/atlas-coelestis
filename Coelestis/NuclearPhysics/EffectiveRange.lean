import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# NP-10 · Effective-range expansion of the s-wave phase shift (proof)

Proofs of the statements in `CoelestisStatements/NuclearPhysics/EffectiveRange.lean`, under the
same names. Catalogue id NP-10.

**Proof sketch.** *Uniqueness.* Subtracting two expansions gives
`(a⁻¹ − a'⁻¹) + ((r₀' − r₀)/2) k² = O(k⁴)` on `𝓝[≠] 0`. Since `k⁴ → 0`, the left side tends to
`0`, while it tends to `a⁻¹ − a'⁻¹`, so `a⁻¹ = a'⁻¹` and `a = a'` (inversion is injective).
Dividing the rest by `k²` gives `(r₀' − r₀)/2 = O(k²) → 0`, so `r₀ = r₀'`.
*Hard sphere.* With `x = kR`, `k cot(−kR) + 1/R − R k²/3 = −(1/R)(x cot x − 1 + x²/3)`. Mathlib's
`Real.cos_bound` and `Real.sin_bound` give `cos x = 1 − x²/2 + c`, `sin x = x − x³/6 + s` with
`|c| ≤ (5/96)|x|⁴`, `|s| ≤ |x|⁵/100` for `|x| ≤ 1`. Then
`x cot x − 1 + x²/3 = (x c − s + x² s/3 − x⁵/18) / sin x`, the numerator is at most `|x|⁵/8`
and `|sin x| ≥ |x|/2`, so the bracket is at most `|x|⁴/4` and the remainder at most `R³k⁴/4`.
This explicit bound on `0 < |k| < 1/R` gives the big-O statement, and uniqueness gives `a = R`,
`r₀ = 2R/3`.
-/

namespace Coelestis.NuclearPhysics

open Filter Topology Asymptotics

/-- **Effective-range expansion.** `HasEffectiveRange δ a r₀` says that the s-wave phase shift `δ`
satisfies `k cot δ(k) = −1/a + r₀ k²/2 + O(k⁴)` as `k → 0` with `k ≠ 0`: the remainder
`k cot δ(k) − (−a⁻¹ + r₀ k²/2)` is big-O of `k⁴` along the punctured neighbourhood `𝓝[≠] 0`. -/
def HasEffectiveRange (δ : ℝ → ℝ) (a r₀ : ℝ) : Prop :=
  (fun k : ℝ => k * Real.cot (δ k) - (-a⁻¹ + r₀ * k ^ 2 / 2)) =O[𝓝[≠] 0] fun k => k ^ 4

/-- The s-wave phase shift of an impenetrable (hard) sphere of radius `R`: `δ(k) = −kR`. -/
def hardSpherePhaseShift (R : ℝ) (k : ℝ) : ℝ := -(k * R)

/-- **The expansion determines `a` and `r₀`.** If `δ` has an effective-range expansion with
parameters `(a, r₀)` and with `(a', r₀')`, then `a = a'` and `r₀ = r₀'`. -/
theorem HasEffectiveRange.unique {δ : ℝ → ℝ} {a r₀ a' r₀' : ℝ}
    (hexp : HasEffectiveRange δ a r₀) (hexp' : HasEffectiveRange δ a' r₀') :
    a = a' ∧ r₀ = r₀' := by
  have hdiff : (fun k : ℝ => (a⁻¹ - a'⁻¹) + (r₀' - r₀) / 2 * k ^ 2) =O[𝓝[≠] 0]
      fun k => k ^ 4 := by
    refine (hexp.sub hexp').congr_left fun k => ?_
    ring
  have h4 : Tendsto (fun k : ℝ => k ^ 4) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => k ^ 4) (𝓝 0) (𝓝 (0 ^ 4)) :=
      ((continuous_pow 4).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hc : a⁻¹ - a'⁻¹ = 0 := by
    have h1 := hdiff.trans_tendsto h4
    have h2 : Tendsto (fun k : ℝ => (a⁻¹ - a'⁻¹) + (r₀' - r₀) / 2 * k ^ 2) (𝓝[≠] 0)
        (𝓝 ((a⁻¹ - a'⁻¹) + (r₀' - r₀) / 2 * 0 ^ 2)) :=
      ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds)
    simpa using tendsto_nhds_unique h2 h1
  have hd : (fun _ : ℝ => (r₀' - r₀) / 2) =O[𝓝[≠] 0] fun k => k ^ 2 := by
    have hmul := (hdiff.mul (isBigO_refl (fun k : ℝ => (k ^ 2)⁻¹) (𝓝[≠] 0)))
    refine (hmul.congr' ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with k hk
      have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
      rw [hc, zero_add, mul_assoc, mul_inv_cancel₀ hk2, mul_one]
    · filter_upwards [self_mem_nhdsWithin] with k hk
      have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
      field_simp
  have h2 : Tendsto (fun k : ℝ => k ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun k : ℝ => k ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) :=
      ((continuous_pow 2).tendsto 0)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hd0 : (r₀' - r₀) / 2 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds (hd.trans_tendsto h2)
  constructor
  · have : a⁻¹ = a'⁻¹ := sub_eq_zero.mp hc
    exact inv_injective this
  · linarith

/-- `x cot x = 1 − x²/3 + O(x⁴)` with the explicit constant `1/4` on `0 < |x| ≤ 1`. -/
private theorem xcot_bound {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| ≤ 1) :
    |x * (Real.cos x / Real.sin x) - (1 - x ^ 2 / 3)| ≤ |x| ^ 4 / 4 := by
  have hc := Real.cos_bound hx1
  have hs := Real.sin_bound hx1
  set c := Real.cos x - (1 - x ^ 2 / 2) with hcdef
  set s := Real.sin x - (x - x ^ 3 / 6) with hsdef
  have hcos : Real.cos x = 1 - x ^ 2 / 2 + c := by rw [hcdef]; ring
  have hsin : Real.sin x = x - x ^ 3 / 6 + s := by rw [hsdef]; ring
  set t := |x| with ht
  have ht0 : 0 < t := abs_pos.mpr hx0
  have ht3 : |x ^ 3| = t ^ 3 := by rw [abs_pow]
  have hsinlow : t / 2 ≤ |Real.sin x| := by
    rw [hsin]
    have h1 : |x| ≤ |x - x ^ 3 / 6 + s| + |x ^ 3 / 6| + |s| := by
      calc |x| = |(x - x ^ 3 / 6 + s) + x ^ 3 / 6 - s| := by ring_nf
        _ ≤ |(x - x ^ 3 / 6 + s) + x ^ 3 / 6| + |s| := abs_sub _ _
        _ ≤ |x - x ^ 3 / 6 + s| + |x ^ 3 / 6| + |s| := by
            gcongr; exact abs_add_le _ _
    rw [abs_div, ht3] at h1
    have : t ^ 3 ≤ t := by
      calc t ^ 3 = t * t ^ 2 := by ring
        _ ≤ t * 1 := by gcongr; nlinarith [abs_nonneg x]
        _ = t := mul_one t
    have : t ^ 5 ≤ t := by
      calc t ^ 5 = t * t ^ 4 := by ring
        _ ≤ t * 1 := by gcongr; exact pow_le_one₀ ht0.le hx1
        _ = t := mul_one t
    norm_num at h1
    linarith
  have hsin0 : Real.sin x ≠ 0 := by
    intro h0; rw [h0, abs_zero] at hsinlow; linarith
  have hN : x * (Real.cos x / Real.sin x) - (1 - x ^ 2 / 3)
      = (x * c - s + x ^ 2 * s / 3 - x ^ 5 / 18) / Real.sin x := by
    field_simp
    rw [hcos, hsin] -- may fail
    ring
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg x]
  have hNb : |x * c - s + x ^ 2 * s / 3 - x ^ 5 / 18| ≤ t ^ 5 / 8 := by
    have e1 : |x * c| = t * |c| := abs_mul x c
    have e2 : |x ^ 2 * s / 3| = t ^ 2 * |s| / 3 := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have e3 : |x ^ 5 / 18| = t ^ 5 / 18 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 18)]
    have tri : |x * c - s + x ^ 2 * s / 3 - x ^ 5 / 18|
        ≤ |x * c| + |s| + |x ^ 2 * s / 3| + |x ^ 5 / 18| := by
      calc _ ≤ |x * c - s + x ^ 2 * s / 3| + |x ^ 5 / 18| := abs_sub _ _
        _ ≤ |x * c - s| + |x ^ 2 * s / 3| + |x ^ 5 / 18| := by
            gcongr; exact abs_add_le _ _
        _ ≤ |x * c| + |s| + |x ^ 2 * s / 3| + |x ^ 5 / 18| := by
            gcongr; exact abs_sub _ _
    rw [e1, e2, e3] at tri
    have hc' : t * |c| ≤ t * (t ^ 4 * (5 / 96)) := by gcongr
    have hs' : t ^ 2 * |s| ≤ 1 * (t ^ 5 / 100) := by
      gcongr
    have : t * (t ^ 4 * (5 / 96)) = t ^ 5 * (5 / 96) := by ring
    have : 0 ≤ t ^ 5 := by positivity
    linarith
  rw [hN, abs_div, div_le_iff₀ (by linarith)]
  calc |x * c - s + x ^ 2 * s / 3 - x ^ 5 / 18| ≤ t ^ 5 / 8 := hNb
    _ = t ^ 4 / 4 * (t / 2) := by ring
    _ ≤ t ^ 4 / 4 * |Real.sin x| := by gcongr

/-- **Explicit remainder bound for the hard sphere.** For `R > 0`, `k ≠ 0` and `|k| R ≤ 1`,
`|k cot δ(k) − (−1/R + (2R/3) k²/2)| ≤ R³ k⁴ / 4` with `δ(k) = −kR`. -/
theorem hardSphere_kcot_bound {R k : ℝ} (hR : 0 < R) (hk : k ≠ 0) (hkR : |k| * R ≤ 1) :
    |k * Real.cot (hardSpherePhaseShift R k) - (-R⁻¹ + 2 * R / 3 * k ^ 2 / 2)|
      ≤ R ^ 3 / 4 * k ^ 4 := by
  have hx0 : k * R ≠ 0 := mul_ne_zero hk hR.ne'
  have hx1 : |k * R| ≤ 1 := by rwa [abs_mul, abs_of_pos hR]
  have hb := xcot_bound hx0 hx1
  have key : k * Real.cot (hardSpherePhaseShift R k) - (-R⁻¹ + 2 * R / 3 * k ^ 2 / 2)
      = -R⁻¹ * (k * R * (Real.cos (k * R) / Real.sin (k * R)) - (1 - (k * R) ^ 2 / 3)) := by
    rw [hardSpherePhaseShift, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
    generalize Real.cos (k * R) / Real.sin (k * R) = q
    field_simp
    ring
  rw [key, abs_mul, abs_neg, abs_inv, abs_of_pos hR]
  calc R⁻¹ * |k * R * (Real.cos (k * R) / Real.sin (k * R)) - (1 - (k * R) ^ 2 / 3)|
      ≤ R⁻¹ * (|k * R| ^ 4 / 4) := by gcongr
    _ = R ^ 3 / 4 * k ^ 4 := by
      rw [abs_mul, abs_of_pos hR, mul_pow, pow_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ k ^ 4)]
      field_simp

/-- **Hard sphere, effective-range expansion.** For `R > 0`, the hard-sphere phase shift satisfies
`k cot δ(k) = −1/R + (2R/3) k²/2 + O(k⁴)`, i.e. `a = R` and `r₀ = 2R/3`. -/
theorem hardSphere_hasEffectiveRange {R : ℝ} (hR : 0 < R) :
    HasEffectiveRange (hardSpherePhaseShift R) R (2 * R / 3) := by
  refine IsBigO.of_bound (R ^ 3 / 4) ?_
  have hball : ∀ᶠ k in 𝓝[≠] (0 : ℝ), |k| < R⁻¹ := by
    have := Metric.ball_mem_nhds (0 : ℝ) (inv_pos.mpr hR)
    filter_upwards [nhdsWithin_le_nhds this] with k hk
    simpa [Metric.mem_ball, Real.dist_eq] using hk
  filter_upwards [self_mem_nhdsWithin, hball] with k hk hkR
  have hkR' : |k| * R ≤ 1 := by
    have := mul_lt_mul_of_pos_right hkR hR
    rw [inv_mul_cancel₀ hR.ne'] at this
    exact this.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ k ^ 4)]
  exact hardSphere_kcot_bound hR hk hkR'

/-- **Hard sphere, scattering length and effective range.** For `R > 0`, the only parameters of an
effective-range expansion of the hard-sphere phase shift are `a = R` and `r₀ = 2R/3`. -/
theorem hardSphere_scatteringLength_effectiveRange {R a r₀ : ℝ} (hR : 0 < R)
    (hexp : HasEffectiveRange (hardSpherePhaseShift R) a r₀) :
    a = R ∧ r₀ = 2 * R / 3 :=
  hexp.unique (hardSphere_hasEffectiveRange hR)

end Coelestis.NuclearPhysics
