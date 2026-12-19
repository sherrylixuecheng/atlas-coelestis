import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# One-dimensional integral estimates

Scalar one-dimensional integral estimates on `Set.Ioi 0`: `(1+u^2)`-power integrability/positivity/
bounds/divergence (R1), poly-times-Gaussian and full sub-Gaussian-moment integrability (R3a/R3b),
and the `K`-scaling identities for `(K^2+u^2)^(-p)` (R2). Everything here is elementary `ℝ`,
Lebesgue, `Set.Ioi 0` analysis — no cylinder/bracket dependency.

Migrated (Phase 1, B-pure) from `TestProject/PDE/HarmonicAnalysis/OneDimIntegralEstimates.lean`
per `ANALYSIS_BASE_LANDAU_RESTART_PLAN.md`. The source file's `BracketCorollaries` section
(instantiating the R2 identities against the old `MixedBracketGeometry`/`LatticeVec` API) is
**not** migrated here: that API no longer exists as such, and its role is already covered, more
generally, by `AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.LineChange`'s
`freqLineChangeOfVar`/`freqDir` (the `(2π)`-free frequency-line change of variables against the
canonical `mixedBracket`/`latticeNorm`). A downstream Phase-3/4 consumer that wants the literal
`∫ (⟨k,kt⟩)^(-2p) dt` combination can compose `integral_const_sq_add_sq_rpow_eq`/
`integral_one_add_one_add_sq_mul_sq_rpow_eq` below with that change of variables directly; nothing
is lost by not restating the composed corollary in advance of a concrete use.

## R1 integrable branch (`lemma_001`, `IF012`)

For `1 < β`:

* `integrableOn_one_add_sq_rpow`: `IntegrableOn (fun u => (1 + u^2) ^ (-β/2)) (Set.Ioi 0)`;
* `zero_lt_integral_one_add_sq_rpow`: `0 < ∫ u in Set.Ioi 0, (1 + u^2) ^ (-β/2)`.

Mechanism: integrability comes from Mathlib's
`integrable_rpow_neg_one_add_norm_sq` with `E = ℝ` (`finrank ℝ ℝ = 1`) and `r = β`,
after rewriting `‖x‖^2 = x^2` on `ℝ` and restricting to `Set.Ioi 0`. Positivity
comes from `setIntegral_pos_iff_support_of_nonneg_ae`: the integrand is everywhere
positive (so its support is all of `ℝ`) and `Set.Ioi 0` has positive (infinite)
volume.

No named constant `c_β` is introduced: positivity is about the set-integral value
directly.
-/

namespace OneDimIntegralEstimates

open MeasureTheory Real Set

/-- **R1 integrability** (`lemma_001`, `IF012` integrable branch): for `1 < β`, the
integrand `(1 + u^2) ^ (-β/2)` is integrable on `Set.Ioi 0`. Obtained from Mathlib's
`integrable_rpow_neg_one_add_norm_sq` with `E = ℝ` (so `finrank ℝ ℝ = 1 < β`), after
rewriting `‖x‖^2 = x^2` and restricting to `Set.Ioi 0`. -/
theorem integrableOn_one_add_sq_rpow {β : ℝ} (hβ : 1 < β) :
    IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-β / 2)) (Set.Ioi 0) := by
  have hnr : ((Module.finrank ℝ ℝ : ℝ)) < β := by simpa using hβ
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hnr
  have heq : (fun x : ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-β / 2))
      = fun u : ℝ => (1 + u ^ 2) ^ (-β / 2) := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
  rw [heq] at h
  exact h.integrableOn

/-- **R1 positivity** (`lemma_001`, `IF012`): for `1 < β`, the set integral
`∫ u in Set.Ioi 0, (1 + u^2) ^ (-β/2)` is strictly positive. The integrand is
everywhere positive (its support is all of `ℝ`) and `Set.Ioi 0` has infinite
volume, so `setIntegral_pos_iff_support_of_nonneg_ae` applies. -/
theorem zero_lt_integral_one_add_sq_rpow {β : ℝ} (hβ : 1 < β) :
    0 < ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2) ^ (-β / 2) := by
  have hint := integrableOn_one_add_sq_rpow hβ
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
  · exact Filter.Eventually.of_forall fun u => Real.rpow_nonneg (by positivity) _
  · have hsupp : Function.support (fun u : ℝ => (1 + u ^ 2) ^ (-β / 2)) = Set.univ := by
      ext u
      simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq]
      exact ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
    rw [hsupp, Set.univ_inter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top

/-- **R1 explicit bound** (`lemma_001`, `IF012`): for `1 < β`,
`∫ u in Set.Ioi 0, (1 + u^2) ^ (-β/2) ≤ 1 + 1/(β-1)`.

Mechanism: split `Set.Ioi 0 = Set.Ioc 0 1 ∪ Set.Ioi 1`.
* Interior `(0,1]`: `1 ≤ 1 + u^2` with nonpositive exponent gives integrand `≤ 1`, and
  `volume (Ioc 0 1) = 1`, so `∫_{Ioc 0 1} ≤ 1`.
* Exterior `(1,∞)`: `u^2 ≤ 1 + u^2` with nonpositive exponent gives
  `(1+u^2)^(-β/2) ≤ (u^2)^(-β/2) = u^(-β)`, and Mathlib's `integral_Ioi_rpow_of_lt`
  evaluates `∫ u in Ioi 1, u^(-β) = 1/(β-1)`. -/
theorem integral_one_add_sq_rpow_le {β : ℝ} (hβ : 1 < β) :
    ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 2) ^ (-β / 2) ≤ 1 + 1 / (β - 1) := by
  -- restrictions of the global R1 integrability to each piece
  have hfint_int : IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-β / 2)) (Set.Ioc 0 1) :=
    (integrableOn_one_add_sq_rpow hβ).mono_set Set.Ioc_subset_Ioi_self
  have hfint_ext : IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-β / 2)) (Set.Ioi 1) :=
    (integrableOn_one_add_sq_rpow hβ).mono_set (Set.Ioi_subset_Ioi zero_le_one)
  -- interior bound: `∫_{Ioc 0 1} ≤ 1`
  have hvol : volume (Set.Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hint_const : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioc 0 1) := integrableOn_const hvol
  have hint : ∫ u in Set.Ioc (0 : ℝ) 1, (1 + u ^ 2) ^ (-β / 2) ≤ 1 := by
    calc ∫ u in Set.Ioc (0 : ℝ) 1, (1 + u ^ 2) ^ (-β / 2)
        ≤ ∫ _u in Set.Ioc (0 : ℝ) 1, (1 : ℝ) :=
          setIntegral_mono_on hfint_int hint_const measurableSet_Ioc
            (fun u _ => Real.rpow_le_one_of_one_le_of_nonpos
              (le_add_of_nonneg_right (sq_nonneg u)) (by linarith))
      _ = 1 := by
          rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc]
          simp
  -- exterior bound: `∫_{Ioi 1} ≤ 1/(β-1)`
  have hgint : IntegrableOn (fun u : ℝ => u ^ (-β)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hcomp : ∀ u ∈ Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-β / 2) ≤ u ^ (-β) := by
    intro u hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu
    have husq : (0 : ℝ) < u ^ 2 := by positivity
    have hstep1 : (1 + u ^ 2) ^ (-β / 2) ≤ (u ^ 2) ^ (-β / 2) :=
      Real.rpow_le_rpow_of_nonpos husq (by linarith) (by linarith)
    have hstep2 : (u ^ 2 : ℝ) ^ (-β / 2) = u ^ (-β) := by
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]
      congr 1
      push_cast
      ring
    rw [← hstep2]; exact hstep1
  have hext : ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-β / 2) ≤ 1 / (β - 1) := by
    calc ∫ u in Set.Ioi (1 : ℝ), (1 + u ^ 2) ^ (-β / 2)
        ≤ ∫ u in Set.Ioi (1 : ℝ), u ^ (-β) :=
          setIntegral_mono_on hfint_ext hgint measurableSet_Ioi hcomp
      _ = 1 / (β - 1) := by
          rw [integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
          have hne : β - 1 ≠ 0 := (by linarith : (0 : ℝ) < β - 1).ne'
          have hne' : -β + 1 ≠ 0 := by intro h; apply hne; linarith
          field_simp
          ring
  -- combine over the split
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hfint_int hfint_ext]
  linarith [hint, hext]

/-- **R1 divergence converse** (`lemma_001`, `IF012` divergent branch): for `β ≤ 1`, the
integrand `(1 + u^2) ^ (-β/2)` is *not* integrable on `Set.Ioi 0`.

Mechanism: restrict the hypothetical integrability to the tail `(1, ∞)`. There `1 ≤ u^2`, so
`1 + u^2 ≤ 2 u^2`, and since `-β/2 ≥ -1/2` (from `β ≤ 1`, with base `1 + u^2 ≥ 1`)
`(1 + u^2) ^ (-β/2) ≥ (1 + u^2) ^ (-1/2) ≥ (2 u^2) ^ (-1/2) = 2^(-1/2) · u^(-1)`.
Equivalently `u^(-1) ≤ 2^(1/2) · (1 + u^2) ^ (-β/2)`, so integrability of the majorant on `Ioi 1`
would force `u ↦ u^(-1)` to be integrable there (`Integrable.mono'`), contradicting
`integrableOn_Ioi_rpow_iff` (`-1 < -1` is false). The minorant exponent `-1/2` is `β`-independent,
so the single argument covers all `β ≤ 1` (including `β ≤ 0`). -/
theorem not_integrableOn_one_add_sq_rpow {β : ℝ} (hβ : β ≤ 1) :
    ¬ IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-β / 2)) (Set.Ioi 0) := by
  intro hint
  -- restrict the (hypothetical) integrability to the tail `(1, ∞)`
  have hint1 : IntegrableOn (fun u : ℝ => (1 + u ^ 2) ^ (-β / 2)) (Set.Ioi 1) :=
    hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  -- `2^(1/2) · 2^(-1/2) = 1`
  have hc2 : (2 : ℝ) ^ ((1 : ℝ) / 2) * 2 ^ (-(1 : ℝ) / 2) = 1 := by
    have hsum : (1 : ℝ) / 2 + -(1 : ℝ) / 2 = 0 := by ring
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hsum, Real.rpow_zero]
  -- pointwise lower bound: `u^(-1) ≤ 2^(1/2) · (1 + u^2)^(-β/2)` on `(1, ∞)`
  have key : ∀ u ∈ Set.Ioi (1 : ℝ),
      u ^ (-(1 : ℝ)) ≤ 2 ^ ((1 : ℝ) / 2) * (1 + u ^ 2) ^ (-β / 2) := by
    intro u hu
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
    have husq : (1 : ℝ) ≤ u ^ 2 := by nlinarith [hu1]
    -- `(2 u^2)^(-1/2) = 2^(-1/2) · u^(-1)`
    have he : ((2 : ℝ) * u ^ 2) ^ (-(1 : ℝ) / 2)
        = 2 ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]
      congr 1
      push_cast
      ring
    -- `(2 u^2)^(-1/2) ≤ (1 + u^2)^(-1/2)` (base monotone, nonpositive exponent)
    have h1 : ((2 : ℝ) * u ^ 2) ^ (-(1 : ℝ) / 2) ≤ (1 + u ^ 2) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [husq]) (by norm_num)
    -- `(1 + u^2)^(-1/2) ≤ (1 + u^2)^(-β/2)` (exponent monotone, base `≥ 1`)
    have h2 : (1 + u ^ 2) ^ (-(1 : ℝ) / 2) ≤ (1 + u ^ 2) ^ (-β / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg u]) (by linarith)
    have h3 : 2 ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ)) ≤ (1 + u ^ 2) ^ (-β / 2) := by
      rw [← he]; exact le_trans h1 h2
    calc u ^ (-(1 : ℝ))
        = 2 ^ ((1 : ℝ) / 2) * (2 ^ (-(1 : ℝ) / 2) * u ^ (-(1 : ℝ))) := by
          rw [← mul_assoc, hc2, one_mul]
      _ ≤ 2 ^ ((1 : ℝ) / 2) * (1 + u ^ 2) ^ (-β / 2) :=
          mul_le_mul_of_nonneg_left h3 (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  -- `u ↦ u^(-1)` would then be integrable on `(1, ∞)`, contradicting the rpow tail criterion
  have hbad : IntegrableOn (fun u : ℝ => u ^ (-(1 : ℝ))) (Set.Ioi 1) := by
    refine (hint1.const_mul (2 ^ ((1 : ℝ) / 2))).mono' ?_ ?_
    · exact ((continuousOn_id' (Set.Ioi 1)).rpow_const
        fun x hx => Or.inl (lt_trans one_pos hx).ne').aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (le_of_lt (lt_trans one_pos hu)) _)]
      exact key u hu
  rw [integrableOn_Ioi_rpow_iff one_pos] at hbad
  norm_num at hbad

/-- **R3a poly×Gaussian integrability** (`lemma_003`): for `0 < a` and `0 ≤ n`, the
integrand `u · exp(-a u²) · (1 + u²)^(n/2)` is integrable on `Set.Ioi 0`.

Mechanism (no existential `M₁`): split `Set.Ioi 0 = Set.Ioc 0 1 ∪ Set.Ioi 1`.
* Interior `(0,1]`: the integrand is continuous on the compact `Icc 0 1`
  (`ContinuousOn.integrableOn_compact`), restricted to `Ioc 0 1`.
* Exterior `(1,∞)`: `1 ≤ u²` gives `1 + u² ≤ 2 u²`, so (rpow base-monotone, `n ≥ 0`)
  `(1 + u²)^(n/2) ≤ 2^(n/2) u^n`, hence the integrand is `≤ 2^(n/2) · (u^(n+1) · exp(-a u²))`.
  The majorant is `2^(n/2)` times Mathlib's `integrableOn_rpow_mul_exp_neg_mul_sq`
  (`s := n+1 > -1`, `b := a > 0`) restricted to `Ioi 1`; dominate via `Integrable.mono'`. -/
theorem integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow {a n : ℝ} (ha : 0 < a) (hn : 0 ≤ n) :
    IntegrableOn
      (fun u : ℝ => u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2)) (Set.Ioi 0) := by
  -- the integrand is continuous everywhere (base `1 + u^2 > 0`)
  have hcont : Continuous
      (fun u : ℝ => u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2)) := by
    have h1 : Continuous (fun u : ℝ => Real.exp (-a * u ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
    have h2 : Continuous (fun u : ℝ => (1 + u ^ 2) ^ (n / 2)) :=
      (continuous_const.add (continuous_pow 2)).rpow_const (fun _ => Or.inr (by linarith))
    exact (continuous_id.mul h1).mul h2
  rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 from
        (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  refine ⟨?_, ?_⟩
  · -- interior `(0,1]`: continuity on the compact `Icc 0 1`
    exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  · -- exterior `(1,∞)`: dominate by `2^(n/2) · (u^(n+1) · exp(-a u²))`
    have hbase : IntegrableOn
        (fun u : ℝ => u ^ (n + 1) * Real.exp (-a * u ^ 2)) (Set.Ioi 1) :=
      (integrableOn_rpow_mul_exp_neg_mul_sq ha (by linarith)).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)
    refine (hbase.const_mul (2 ^ (n / 2))).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu1 : (1 : ℝ) < u := hu
    have hu0 : (0 : ℝ) < u := lt_trans one_pos hu1
    have hfnn : (0 : ℝ) ≤ u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2) :=
      mul_nonneg (mul_nonneg hu0.le (Real.exp_pos _).le) (Real.rpow_nonneg (by positivity) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
    -- `(1 + u²)^(n/2) ≤ 2^(n/2) u^n` on the tail
    have hpoly : (1 + u ^ 2) ^ (n / 2) ≤ 2 ^ (n / 2) * u ^ n := by
      have h1 : (1 + u ^ 2) ^ (n / 2) ≤ (2 * u ^ 2) ^ (n / 2) :=
        Real.rpow_le_rpow (by positivity) (by nlinarith [hu1, sq_nonneg (u - 1)]) (by linarith)
      have h2 : (2 * u ^ 2 : ℝ) ^ (n / 2) = 2 ^ (n / 2) * u ^ n := by
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu0.le]
        congr 1
        ring
      rw [h2] at h1; exact h1
    calc u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2)
        ≤ u * Real.exp (-a * u ^ 2) * (2 ^ (n / 2) * u ^ n) :=
          mul_le_mul_of_nonneg_left hpoly (mul_nonneg hu0.le (Real.exp_pos _).le)
      _ = 2 ^ (n / 2) * (u ^ (n + 1) * Real.exp (-a * u ^ 2)) := by
          rw [show u ^ (n + 1) = u ^ n * u from by rw [Real.rpow_add hu0, Real.rpow_one]]
          ring

/-- **R3b full sub-Gaussian moment** (`lemma_004`, `IF010`): for `0 < a`, `0 ≤ n`,
`0 ≤ lam`, `0 ≤ s`, `s < 1`, the full moment integrand
`u · exp(-a u²) · (1 + u²)^(n/2) · exp(lam u^s)` is integrable on `Set.Ioi 0`.

Mechanism: case split on `lam`.
* `lam = 0`: the sub-Gaussian factor `exp(0 · u^s) = 1`, so the integrand collapses to the
  `lemma_003` (R3a) integrand `integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow`.
* `lam > 0`: set `u₀ := (2 lam / a) ^ (1/(2-s))` (`2 - s > 0` since `s < 1`) and `u₁ := max u₀ 1`.
  Split `Set.Ioi 0 = Set.Ioc 0 u₁ ∪ Set.Ioi u₁`. On the compact interior `Icc 0 u₁` the
  integrand is continuous (`ContinuousOn.integrableOn_compact`). On the tail `Ioi u₁`,
  `u ≥ u₀` gives the threshold `u^(2-s) ≥ 2 lam / a`, equivalently (multiplying by
  `(a/2) u^s > 0`) `lam u^s ≤ (a/2) u²`, hence `exp(-a u² + lam u^s) ≤ exp(-(a/2) u²)`
  (`Real.exp_le_exp`); the integrand is therefore dominated by the `lemma_003` integrand with
  `a → a/2 > 0`, integrable by `integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow` restricted to
  `Ioi u₁` (`Integrable.mono'`). Note `s < 1` is stronger than the proof needs (`2 - s > 0`
  suffices); it is preserved verbatim per the source. -/
theorem integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow_mul_exp_rpow
    {a n lam s : ℝ} (ha : 0 < a) (hn : 0 ≤ n) (hlam : 0 ≤ lam)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IntegrableOn
      (fun u : ℝ => u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2)
        * Real.exp (lam * u ^ s)) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le hlam with hlam0 | hlampos
  · -- `lam = 0`: the sub-Gaussian factor is `1`, reducing to R3a
    subst hlam0
    have heq : (fun u : ℝ => u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2)
          * Real.exp (0 * u ^ s))
        = (fun u : ℝ => u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2)) := by
      funext u
      rw [zero_mul, Real.exp_zero, mul_one]
    rw [heq]
    exact integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow ha hn
  · -- `lam > 0`: threshold + domination by the R3a integrand with rate `a/2`
    -- continuity of the full integrand (the sub-Gaussian factor included)
    have hcont_rpow_s : Continuous (fun u : ℝ => u ^ s) :=
      continuous_iff_continuousAt.mpr fun x => Real.continuousAt_rpow_const x s (Or.inr hs0)
    have hcont : Continuous (fun u : ℝ => u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2)
        * Real.exp (lam * u ^ s)) := by
      have h1 : Continuous (fun u : ℝ => Real.exp (-a * u ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))
      have h2 : Continuous (fun u : ℝ => (1 + u ^ 2) ^ (n / 2)) :=
        (continuous_const.add (continuous_pow 2)).rpow_const (fun _ => Or.inr (by linarith))
      have h3 : Continuous (fun u : ℝ => Real.exp (lam * u ^ s)) :=
        Real.continuous_exp.comp (continuous_const.mul hcont_rpow_s)
      exact ((continuous_id.mul h1).mul h2).mul h3
    -- threshold data
    have hb : (0 : ℝ) < 2 - s := by linarith
    have hbne : (2 : ℝ) - s ≠ 0 := ne_of_gt hb
    have hca : (0 : ℝ) < 2 * lam / a := div_pos (by linarith) ha
    set u₀ : ℝ := (2 * lam / a) ^ (1 / (2 - s)) with hu0def
    set u₁ : ℝ := max u₀ 1 with hu1def
    have hu0nonneg : (0 : ℝ) ≤ u₀ := by rw [hu0def]; exact Real.rpow_nonneg hca.le _
    have hu0pow : u₀ ^ (2 - s) = 2 * lam / a := by
      rw [hu0def, ← Real.rpow_mul hca.le, one_div, inv_mul_cancel₀ hbne, Real.rpow_one]
    have hu0le : u₀ ≤ u₁ := by rw [hu1def]; exact le_max_left u₀ 1
    have h1le : (1 : ℝ) ≤ u₁ := by rw [hu1def]; exact le_max_right u₀ 1
    have hu1nonneg : (0 : ℝ) ≤ u₁ := le_trans zero_le_one h1le
    -- domain split
    rw [show Set.Ioi (0 : ℝ) = Set.Ioc 0 u₁ ∪ Set.Ioi u₁ from
          (Set.Ioc_union_Ioi_eq_Ioi hu1nonneg).symm, integrableOn_union]
    refine ⟨?_, ?_⟩
    · -- interior `(0, u₁]`: continuity on the compact `Icc 0 u₁`
      exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · -- exterior `(u₁, ∞)`: dominate by the R3a integrand with rate `a/2`
      have hmaj : IntegrableOn
          (fun u : ℝ => u * Real.exp (-(a / 2) * u ^ 2) * (1 + u ^ 2) ^ (n / 2)) (Set.Ioi u₁) :=
        (integrableOn_mul_exp_neg_mul_sq_one_add_sq_rpow
          (by linarith : (0 : ℝ) < a / 2) hn).mono_set (Set.Ioi_subset_Ioi hu1nonneg)
      refine hmaj.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have huu1 : u₁ < u := hu
      have huu0 : u₀ ≤ u := le_trans hu0le huu1.le
      have hu1 : (1 : ℝ) ≤ u := le_trans h1le huu1.le
      have hupos : (0 : ℝ) < u := lt_of_lt_of_le one_pos hu1
      have hus_pos : (0 : ℝ) < u ^ s := Real.rpow_pos_of_pos hupos s
      -- threshold: `2 lam / a ≤ u^(2-s)`
      have hthr : 2 * lam / a ≤ u ^ (2 - s) := by
        rw [← hu0pow]; exact Real.rpow_le_rpow hu0nonneg huu0 hb.le
      -- core exponent comparison: `lam u^s ≤ (a/2) u²`
      have hpow2 : u ^ (2 : ℝ) = u ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hfactor : (0 : ℝ) < a / 2 * u ^ s := mul_pos (div_pos ha (by norm_num)) hus_pos
      have ha0 : a ≠ 0 := ne_of_gt ha
      have hcore : lam * u ^ s ≤ a / 2 * u ^ 2 := by
        have hmul : a / 2 * u ^ s * (2 * lam / a) ≤ a / 2 * u ^ s * u ^ (2 - s) :=
          mul_le_mul_of_nonneg_left hthr hfactor.le
        have e1 : a / 2 * u ^ s * (2 * lam / a) = lam * u ^ s := by field_simp
        have e2 : a / 2 * u ^ s * u ^ (2 - s) = a / 2 * u ^ 2 := by
          rw [mul_assoc, ← Real.rpow_add hupos, show s + (2 - s) = (2 : ℝ) by ring, hpow2]
        calc lam * u ^ s = a / 2 * u ^ s * (2 * lam / a) := e1.symm
          _ ≤ a / 2 * u ^ s * u ^ (2 - s) := hmul
          _ = a / 2 * u ^ 2 := e2
      -- exp domination: `exp(-a u²) exp(lam u^s) ≤ exp(-(a/2) u²)`
      have hexp : Real.exp (-a * u ^ 2) * Real.exp (lam * u ^ s)
          ≤ Real.exp (-(a / 2) * u ^ 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [hcore])
      -- pointwise bound `‖integrand‖ ≤ majorant`
      have hP : (0 : ℝ) ≤ u * (1 + u ^ 2) ^ (n / 2) :=
        mul_nonneg hupos.le (Real.rpow_nonneg (by positivity) _)
      have hnn : (0 : ℝ) ≤ u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2)
          * Real.exp (lam * u ^ s) :=
        mul_nonneg (mul_nonneg (mul_nonneg hupos.le (Real.exp_pos _).le)
          (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      calc u * Real.exp (-a * u ^ 2) * (1 + u ^ 2) ^ (n / 2) * Real.exp (lam * u ^ s)
          = (u * (1 + u ^ 2) ^ (n / 2)) * (Real.exp (-a * u ^ 2) * Real.exp (lam * u ^ s)) := by
            ring
        _ ≤ (u * (1 + u ^ 2) ^ (n / 2)) * Real.exp (-(a / 2) * u ^ 2) :=
            mul_le_mul_of_nonneg_left hexp hP
        _ = u * Real.exp (-(a / 2) * u ^ 2) * (1 + u ^ 2) ^ (n / 2) := by ring

/-- **R2 scalar `eq:scaled-u`** (`lemma_002`, K-scaling identity): for `1/2 < p` and
`0 < K`,
`∫ u in Set.Ioi 0, (K² + u²) ^ (-p) = K ^ (1 - 2p) · ∫ w in Set.Ioi 0, (1 + w²) ^ (-p)`.

Mechanism: the positive change of variables `u = K w` via Mathlib's
`integral_comp_mul_left_Ioi` (which maps `Set.Ioi 0 → Set.Ioi 0`) gives
`∫ w in Ioi 0, (K² + (K w)²)^(-p) = K⁻¹ • ∫ u in Ioi 0, (K² + u²)^(-p)`. Factoring
`K² + (K w)² = K² (1 + w²)` and `Real.mul_rpow` (both factors nonneg) turns the scaled
integrand into `(K²)^(-p) · (1 + w²)^(-p)`, so the constant pulls out via
`integral_const_mul`. Rearranging and `(K²)^(-p) = K^(-(2p))`, `K · K^(-(2p)) = K^(1-2p)`
isolates the `u`-integral. No integrability hypothesis is needed: the change of variables
is an unconditional identity. -/
theorem integral_const_sq_add_sq_rpow_eq {p K : ℝ} (_hp : 1 / 2 < p) (hK : 0 < K) :
    ∫ u in Set.Ioi (0 : ℝ), (K ^ 2 + u ^ 2) ^ (-p)
      = K ^ (1 - 2 * p) * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p) := by
  have hKne : K ≠ 0 := ne_of_gt hK
  -- factor the scaled integrand
  have hpt : ∀ x : ℝ, (K ^ 2 + (K * x) ^ 2) ^ (-p) = (K ^ 2) ^ (-p) * (1 + x ^ 2) ^ (-p) := by
    intro x
    rw [show K ^ 2 + (K * x) ^ 2 = K ^ 2 * (1 + x ^ 2) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  -- `(K²)^(-p) = K^(-(2p))`
  have hKpow : (K ^ 2) ^ (-p) = K ^ (-(2 * p)) := by
    rw [← Real.rpow_natCast K 2, ← Real.rpow_mul hK.le]
    congr 1
    push_cast; ring
  -- `K · (K²)^(-p) = K^(1-2p)`
  have hconst : K * (K ^ 2) ^ (-p) = K ^ (1 - 2 * p) := by
    rw [hKpow, show (1 - 2 * p : ℝ) = 1 + -(2 * p) by ring, Real.rpow_add hK, Real.rpow_one]
  -- change of variables `u = K w`
  have hcov := integral_comp_mul_left_Ioi (fun u : ℝ => (K ^ 2 + u ^ 2) ^ (-p)) 0 hK
  simp only [mul_zero, smul_eq_mul] at hcov
  -- evaluate the scaled integral
  have hX : (∫ x in Set.Ioi (0 : ℝ), (K ^ 2 + (K * x) ^ 2) ^ (-p))
      = (K ^ 2) ^ (-p) * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ => hpt x), integral_const_mul]
  -- combine: `(K²)^(-p) · I = K⁻¹ · Y`
  have key : (K ^ 2) ^ (-p) * (∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p))
      = K⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (K ^ 2 + u ^ 2) ^ (-p) := hX.symm.trans hcov
  have hY : (∫ u in Set.Ioi (0 : ℝ), (K ^ 2 + u ^ 2) ^ (-p))
      = K * ((K ^ 2) ^ (-p) * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p)) := by
    rw [key, ← mul_assoc, mul_inv_cancel₀ hKne, one_mul]
  rw [hY, ← mul_assoc, hconst]

/-- **R2 scalar `eq:scaled-t`** (`lemma_002`, m-scaling reduction): for `1/2 < p` and
`0 < m`,
`∫ t in Set.Ioi 0, (1 + (1 + t²) · m²) ^ (-p)
  = m⁻¹ · (1 + m²) ^ ((1 - 2p)/2) · ∫ w in Set.Ioi 0, (1 + w²) ^ (-p)`.

Mechanism: with `K := Real.sqrt (1 + m²)` (so `K² = 1 + m² > 0`, `K > 0`), the base factors
as `1 + (1 + t²) · m² = (1 + m²) + (m t)² = K² + (m t)²`. The positive change of variables
`u = m t` via `integral_comp_mul_left_Ioi` (mapping `Set.Ioi 0 → Set.Ioi 0`) turns the
`t`-integral into `m⁻¹ · ∫ u in Ioi 0, (K² + u²)^(-p)`, which is the `eq:scaled-u` integral
`integral_const_sq_add_sq_rpow_eq` at this `K`, giving the factor `K^(1-2p)`. Finally
`K^(1-2p) = (1 + m²)^((1-2p)/2)` via `Real.sqrt_eq_rpow` and `Real.rpow_mul` (base `≥ 0`).
`m` plays the role of `|k|`; `K` plays `⟨k⟩`. The identity is exact (no integrability
hypothesis is needed: both reductions are unconditional changes of variables). -/
theorem integral_one_add_one_add_sq_mul_sq_rpow_eq {p m : ℝ} (hp : 1 / 2 < p) (hm : 0 < m) :
    ∫ t in Set.Ioi (0 : ℝ), (1 + (1 + t ^ 2) * m ^ 2) ^ (-p)
      = m⁻¹ * (1 + m ^ 2) ^ ((1 - 2 * p) / 2)
        * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p) := by
  set K : ℝ := Real.sqrt (1 + m ^ 2) with hKdef
  have hpos : (0 : ℝ) < 1 + m ^ 2 := by positivity
  have hKpos : 0 < K := by rw [hKdef]; exact Real.sqrt_pos.mpr hpos
  have hK2 : K ^ 2 = 1 + m ^ 2 := by rw [hKdef]; exact Real.sq_sqrt hpos.le
  -- rewrite the base: `1 + (1 + t²) m² = K² + (m t)²`
  have hpt : ∀ t : ℝ, (1 + (1 + t ^ 2) * m ^ 2) ^ (-p) = (K ^ 2 + (m * t) ^ 2) ^ (-p) := by
    intro t; congr 1; rw [hK2]; ring
  -- change of variables `u = m t`
  have hcov := integral_comp_mul_left_Ioi (fun u : ℝ => (K ^ 2 + u ^ 2) ^ (-p)) 0 hm
  simp only [mul_zero, smul_eq_mul] at hcov
  -- `eq:scaled-u` identity at this `K`
  have hM006 := integral_const_sq_add_sq_rpow_eq hp hKpos
  -- `K^(1-2p) = (1 + m²)^((1-2p)/2)`
  have hKpow : K ^ (1 - 2 * p) = (1 + m ^ 2) ^ ((1 - 2 * p) / 2) := by
    rw [hKdef, Real.sqrt_eq_rpow, ← Real.rpow_mul hpos.le]
    congr 1; ring
  calc ∫ t in Set.Ioi (0 : ℝ), (1 + (1 + t ^ 2) * m ^ 2) ^ (-p)
      = ∫ t in Set.Ioi (0 : ℝ), (K ^ 2 + (m * t) ^ 2) ^ (-p) :=
        setIntegral_congr_fun measurableSet_Ioi (fun t _ => hpt t)
    _ = m⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (K ^ 2 + u ^ 2) ^ (-p) := hcov
    _ = m⁻¹ * (K ^ (1 - 2 * p) * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p)) := by rw [hM006]
    _ = m⁻¹ * (1 + m ^ 2) ^ ((1 - 2 * p) / 2)
          * ∫ w in Set.Ioi (0 : ℝ), (1 + w ^ 2) ^ (-p) := by rw [hKpow, mul_assoc]

/-! ## Gevrey line integrals at a sub-linear exponent, and the affine change of variables

Prerequisites for the drift-window estimate of
`AnalysisBase.FunctionSpaces.DriftWindowIntegral` (P12 `lem:P12-window`).  Two facts about the
whole line, both about the *Gevrey* profile `w ↦ exp(-β·|w|^s)` at a **sub-linear** exponent
`0 < s` (the regime `s < 1` is the one the consumer lives in):

* it is integrable over `ℝ` (`integrable_exp_neg_rpow_abs`, via the `Set.Ioi 0` half
  `integrableOn_Ioi_exp_neg_rpow_abs` and the base adapter
  `integrableOn_Ioi_rpow_mul_exp_neg_rpow`);
* an *even* integrable profile composed with an invertible affine map of the line integrates to
  `|c|⁻¹` times its own integral (`integral_comp_affine_even`).

**Upstream proof.**  The original Mathlib lemma `integrableOn_rpow_mul_exp_neg_mul_rpow`
required the exponential's `rpow` power to be `≥ 1`.  The change of variables `v = u^s`
(`integrableOn_Ioi_comp_rpow_iff'`) turns the exponent into `v^1` and shifts the polynomial
weight from `σ` to `τ = (σ+1)/s - 1`, still `> -1`.

**Duplication, tracked.** These four declarations duplicate
`LandauDamping/Echo/ExponentAlgebra.lean` (`integrableOn_Ioi_rpow_mul_exp_neg_rpow`,
`integrableOn_Ioi_exp_neg_rpow_abs`, `integrable_exp_neg_rpow_abs`) and
`LandauDamping/Echo/ScalarEcho.lean` (`integral_comp_affine_even`) statement-for-statement.  The
duplication is deliberate and unavoidable in this direction: `AnalysisBase` is a *dependency* of
`LandauDamping`, so those proofs cannot be imported here.  Deduplication (the domain repo
re-exporting these instead of carrying its own) is tracked as `PROM-P12-echo-scalars` in
`LandauDamping/_formalization/deferrals.yaml`.
-/

/-- **Base Gevrey half-line integral adapter.**  For `β > 0`, `0 < s` and `σ > -1` the profile
`u ↦ u^σ · exp(-β·u^s)` is integrable on `(0,∞)`.  Both powers are `Real.rpow`, and `s` is
allowed to be `< 1` — that is the whole point.

Proof: the change of variables `v = u^s` (`integrableOn_Ioi_comp_rpow_iff'`) reduces to Mathlib's
Gamma-type integral `integrableOn_rpow_mul_exp_neg_mul_rpow` at exponential power `1` and shifted
polynomial weight `τ = (σ+1)/s - 1 > -1`. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_rpow {β s σ : ℝ}
    (hβ : 0 < β) (hs : 0 < s) (hσ : -1 < σ) :
    IntegrableOn (fun u : ℝ => u ^ σ * Real.exp (-β * u ^ s)) (Set.Ioi 0) := by
  have hsne : s ≠ 0 := hs.ne'
  set τ : ℝ := (σ + 1) / s - 1 with hτ_def
  have hτ : -1 < τ := by
    have h1 : 0 < (σ + 1) / s := div_pos (by linarith) hs
    rw [hτ_def]; linarith
  -- Base Gamma-type integral (exponential `rpow` power `= 1`, polynomial weight `τ`).
  have hbase : IntegrableOn (fun v : ℝ => v ^ τ * Real.exp (-β * v ^ (1 : ℝ))) (Set.Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hτ one_pos hβ
  -- Change of variables `v = u ^ s`.
  have hstep := (integrableOn_Ioi_comp_rpow_iff'
    (fun v : ℝ => v ^ τ * Real.exp (-β * v ^ (1 : ℝ))) hsne).mpr hbase
  refine hstep.congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu' : (0 : ℝ) < u := hu
  simp only [smul_eq_mul]
  rw [Real.rpow_one, ← Real.rpow_mul hu'.le, ← mul_assoc, ← Real.rpow_add hu']
  have hexp : (s - 1) + s * τ = σ := by
    rw [hτ_def]; field_simp; ring
  rw [hexp]

/-- **The Gevrey profile is integrable on `(0,∞)`.**  For `β > 0` and `0 < s`, the map
`w ↦ exp(-β·|w|^s)` is integrable on `Set.Ioi 0` (where `|w| = w`).  Specialization of
`integrableOn_Ioi_rpow_mul_exp_neg_rpow` at polynomial weight `σ = 0`. -/
theorem integrableOn_Ioi_exp_neg_rpow_abs {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    IntegrableOn (fun w : ℝ => Real.exp (-β * |w| ^ s)) (Set.Ioi 0) := by
  refine (integrableOn_Ioi_rpow_mul_exp_neg_rpow hβ hs (σ := 0) (by norm_num)).congr_fun
    (fun u hu => ?_) measurableSet_Ioi
  have hu' : (0 : ℝ) < u := hu
  simp only [Real.rpow_zero, one_mul, abs_of_pos hu']

/-- **The Gevrey profile is integrable on the whole line.**  For `β > 0` and `0 < s`, the even map
`w ↦ exp(-β·|w|^s)` is integrable over `ℝ`.  The `(-∞,0)` half is reduced to the `(0,∞)` half by
the measure-preserving reflection `w ↦ -w` (using `|-w| = |w|`), mirroring Mathlib's whole-line
Gaussian argument. -/
theorem integrable_exp_neg_rpow_abs {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) :
    Integrable (fun w : ℝ => Real.exp (-β * |w| ^ s)) := by
  rw [← integrableOn_univ, ← @Iio_union_Ici ℝ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, integrableOn_Ioi_exp_neg_rpow_abs hβ hs⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero, abs_neg]
  exact integrableOn_Ioi_exp_neg_rpow_abs hβ hs

/-- **Affine change of variables on the whole line for an even profile.**  For `c ≠ 0` and an even
integrable `F₀`, the composite `τ ↦ F₀ (b - c·τ)` is integrable and

`∫_ℝ F₀ (b - c·τ) dτ = |c|⁻¹ · ∫_ℝ F₀`.

(Substitution `w = b - c·τ`, `|dw| = |c| dτ`.)  Evenness is what lets the orientation-reversing
map be rewritten as the orientation-preserving `τ ↦ c·τ - b` before Mathlib's dilation and
translation invariance lemmas are applied. -/
theorem integral_comp_affine_even {b c : ℝ} (hc : c ≠ 0)
    (F0 : ℝ → ℝ) (hF0int : Integrable F0) (hF0even : ∀ w : ℝ, F0 (-w) = F0 w) :
    Integrable (fun τ : ℝ => F0 (b - c * τ)) ∧
      (∫ τ : ℝ, F0 (b - c * τ)) = |c|⁻¹ * ∫ w : ℝ, F0 w := by
  set H : ℝ → ℝ := fun u => F0 (u - b) with hHdef
  have hEq : (fun τ : ℝ => F0 (b - c * τ)) = fun τ : ℝ => H (c * τ) := by
    funext τ
    simp only [hHdef]
    rw [show c * τ - b = -(b - c * τ) by ring, hF0even]
  have hHint : Integrable H := hF0int.comp_sub_right b
  refine ⟨?_, ?_⟩
  · rw [hEq]; exact (integrable_comp_mul_left_iff H hc).mpr hHint
  · rw [hEq, Measure.integral_comp_mul_left H c]
    change |c⁻¹| • (∫ u : ℝ, F0 (u - b)) = |c|⁻¹ * ∫ w : ℝ, F0 w
    rw [integral_sub_right_eq_self F0 b, smul_eq_mul, abs_inv]

end OneDimIntegralEstimates
