import Coelestis.SoftMatter.WormLikeChain
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for PS-10 · Worm-like chain (Kratky–Porod)

1. **The hypotheses can hold together** (the statements are not vacuous): the exponential
   correlation `exp(−|s − s'|/P)` itself satisfies the hypothesis of
   `meanSq_of_tangentCorrelation` for every `P`, `L`; so does a function that agrees with it only on
   the square `[0, L]²` (here: `0` outside); and `P = L = 1` satisfy `P > 0`, `L ≥ 0`.
2. **Known answers**:
   * `P = L = 1`: `⟨R²⟩ = 2 − 2(1 − e⁻¹) = 2/e`, and numerically `0.7357 < 2/e < 0.7358`
     (`e⁻¹ ≈ 0.367879`); this lies between the coil value `2PL = 2` and the rod value `L² = 1`
     as it must (`⟨R²⟩ ≤ L²`);
   * `P = 1, L = 2`: `⟨R²⟩ = 4 − 2(1 − e⁻²) = 2 + 2e⁻²`;
   * the double integral of a correlation that agrees with `exp(−|s − s'|)` only on `[0, 1]²`
     is again `2/e`.
-/

namespace Coelestis.SoftMatter.WormLikeChainTest

open Real Coelestis.SoftMatter

/-- Non-vacuity: the exponential tangent correlation satisfies the hypothesis of
`meanSq_of_tangentCorrelation`. -/
private theorem tangentCorrelation_witness (P L : ℝ) :
    ∃ corr : ℝ → ℝ → ℝ, ∀ s ∈ Set.Icc 0 L, ∀ s' ∈ Set.Icc 0 L,
      corr s s' = exp (-|s - s'| / P) :=
  ⟨fun s s' => exp (-|s - s'| / P), fun _ _ _ _ => rfl⟩

/-- Known answer: `⟨R²⟩ = 2/e` for `P = L = 1`. -/
private theorem wlcMeanSq_one_one : wlcMeanSq 1 1 = 2 * exp (-1) := by
  rw [wlcMeanSq_eq one_pos zero_le_one]
  simp only [div_one, one_pow, mul_one]
  ring

/-- Known answer, numerically: `0.7357 < ⟨R²⟩ < 0.7358` for `P = L = 1`. -/
private theorem wlcMeanSq_one_one_numeric : 0.7357 < wlcMeanSq 1 1 ∧ wlcMeanSq 1 1 < 0.7358 := by
  rw [wlcMeanSq_one_one]
  constructor <;> linarith [exp_neg_one_gt_d9, exp_neg_one_lt_d9]

/-- Known answer: `⟨R²⟩ = 2 + 2e⁻²` for `P = 1`, `L = 2`. -/
private theorem wlcMeanSq_one_two : wlcMeanSq 1 2 = 2 + 2 * exp (-2) := by
  rw [wlcMeanSq_eq one_pos zero_le_two]
  simp only [div_one, one_pow, mul_one]
  ring

/-- The correlation only matters on `[0, L]²`: a correlation equal to `exp(−|s − s'|)` there and
`0` elsewhere has the same double integral `2/e` over `[0, 1]²`. -/
private theorem truncatedCorrelation_example :
    ∫ s in (0 : ℝ)..1, ∫ s' in (0 : ℝ)..1,
      (if s ∈ Set.Icc (0 : ℝ) 1 ∧ s' ∈ Set.Icc (0 : ℝ) 1 then exp (-|s - s'| / 1) else 0) =
      2 * exp (-1) := by
  rw [meanSq_of_tangentCorrelation one_pos zero_le_one
    (fun s s' => if s ∈ Set.Icc (0 : ℝ) 1 ∧ s' ∈ Set.Icc (0 : ℝ) 1 then exp (-|s - s'| / 1) else 0)
    (fun s hs s' hs' => if_pos ⟨hs, hs'⟩)]
  simp only [div_one, one_pow, mul_one]
  ring

/-- The bounds `0 ≤ ⟨R²⟩ ≤ L²` at `P = L = 1`, from the general theorems. -/
example : 0 ≤ wlcMeanSq 1 1 ∧ wlcMeanSq 1 1 ≤ 1 ^ 2 :=
  ⟨wlcMeanSq_nonneg one_pos zero_le_one, wlcMeanSq_le_sq one_pos zero_le_one⟩

/-- The limit theorems apply (their hypotheses hold) at `L = 1` and `P = 1`. -/
example : Filter.Tendsto (fun P => wlcMeanSq P 1 / 1 ^ 2) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun L => wlcMeanSq 1 L / (2 * 1 * L)) Filter.atTop (nhds 1) :=
  ⟨wlcMeanSq_rod_limit one_pos, wlcMeanSq_coil_limit one_pos⟩

end Coelestis.SoftMatter.WormLikeChainTest
