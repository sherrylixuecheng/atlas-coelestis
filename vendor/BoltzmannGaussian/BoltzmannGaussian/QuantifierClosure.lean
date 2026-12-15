import BoltzmannGaussian.PaperAAbstract
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantifier closure for Paper A

These declarations formalize the parameter-selection and elementary threshold
steps used after the analytic obstruction has been produced.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- Arbitrarily small positive failing parameters produce a failing sequence
converging to zero. -/
theorem arbitrarilySmallFailureSequence
    {Fails : ℝ → Prop}
    (hsmall : ∀ b : ℝ, 0 < b → ∃ δ : ℝ, 0 < δ ∧ δ < b ∧ Fails δ) :
    ∃ δ : ℕ → ℝ,
      Tendsto δ atTop (𝓝 0) ∧
      ∀ n, 0 < δ n ∧ δ n < 1 / (n + 1 : ℝ) ∧ Fails (δ n) := by
  choose δ hδ using fun n : ℕ =>
    hsmall (1 / (n + 1 : ℝ)) (by positivity)
  refine ⟨δ, ?_, hδ⟩
  have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact squeeze_zero (fun n => (hδ n).1.le)
    (fun n => (hδ n).2.1.le) (by simpa using hzero)

/-- The local counterexample's exponent condition `r > 5/6` implies
`q = 2r-1 > 2/3`. -/
theorem localPreparationExponentLower {r : ℝ} (hr : 5 / 6 < r) :
    2 / 3 < 2 * r - 1 := by linarith

/-- The same preparation range with `r < 1` gives `q = 2r-1 < 1`. -/
theorem localPreparationExponentUpper {r : ℝ} (hr : r < 1) :
    2 * r - 1 < 1 := by linarith

/-- The radial tail exponent in the two-region positivity proof is negative
exactly in the required strict range. -/
theorem positivityTailExponentNegative
    {q : ℝ} (hqLower : 2 / 3 < q) (hqUpper : q < 1) :
    2 - q / (1 - q) < 0 := by
  have hden : 0 < 1 - q := sub_pos.mpr hqUpper
  rw [sub_lt_zero]
  apply (lt_div_iff₀ hden).2
  linarith

/-- For the cosine background, `a > 1/3` is precisely enough for the
factor-two prepared-tail obstruction. -/
theorem factorTwoPreparedGap {a : ℝ} (ha : 1 / 3 < a) :
    (1 / 2 : ℝ) * (1 + a) > 1 - a := by linarith

/-- The local-weight counterexample can simultaneously satisfy the standard
comparison `T_+ < 2 T_-` when `a < 1/3`. -/
theorem cosineTemperatureRatioBelowTwo {a : ℝ} (ha : a < 1 / 3) :
    1 + a < 2 * (1 - a) := by linarith

/-- A universal positive-time claim fails once every proposed bound produces
one strict quadratic envelope witness. -/
theorem noUniversalBoundOfStrictQuadraticWitness
    {Bound : Prop}
    (hbridge : Bound →
      ∃ (r G : ℕ → ℝ) (gap : ℝ) (lowerOrder : ℝ → ℝ),
        Tendsto r atTop atTop ∧ 0 < gap ∧
        Tendsto (fun x => lowerOrder x / x ^ (2 : ℝ)) atTop (𝓝 0) ∧
        (∀ᶠ n : ℕ in atTop,
          Real.exp (gap * r n ^ (2 : ℝ) + lowerOrder (r n)) ≤ G n) ∧
        (∀ᶠ n : ℕ in atTop, G n ≤ 1)) :
    ¬ Bound := by
  intro hBound
  obtain ⟨r, G, gap, lowerOrder, hr, hgap, hlo, hlower, hupper⟩ := hbridge hBound
  exact strictQuadraticEnvelopeContradiction hr hgap hlo hlower hupper

/-- Prepared-tail failure at every scale closes to the sequence conclusion of
Paper A's prepared-tail theorem. -/
theorem preparedFailureSequenceClosure
    {Fails : ℝ → Prop}
    (hscale : ∀ barδ : ℝ, 0 < barδ →
      ∃ δ : ℝ, 0 < δ ∧ δ < barδ ∧ Fails δ) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧ ∀ n, Fails (δ n) := by
  obtain ⟨δ, hδzero, hδ⟩ := arbitrarilySmallFailureSequence hscale
  exact ⟨δ, hδzero, fun n => (hδ n).2.2⟩

end BoltzmannGaussian
