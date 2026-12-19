import AnalysisBase.HarmonicAnalysis.Cylinder.SourceNormalized.Words
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Velocity-weighted `L²` moment comparability

Phase-3 slice 1, items P3.1.1–P3.1.12 — the re-home of
`TestProject/PDE/HarmonicAnalysis/CylinderVelocityWeights.lean` onto the canonical Cylinder
foundation.

## What this file adds over `SourceNormalized/Words.lean`

`Words.lean` (items 25.1–25.9) already carries the velocity bracket `⟨v⟩`, the word monomials
`v^j`, the moment sum `M_m(v)`, and the bare two-sided bound
`2^{-m}⟨v⟩^{2m} ≤ M_m(v) ≤ ⟨v⟩^{2m}` with **explicit** constants.  Thirty-four of the source
file's forty declarations are covered by that item block, or are bookkeeping for the literal
multi-index representation that fork `F7-A` deliberately did not use; see the blueprint's reuse
audit.  What is genuinely new here:

* a small **named `rpow` API** on `velocityBracket` (items 1–7) — the source's `velocityWeight
  (σ : ℝ) v := ⟨v⟩ ^ σ` is *not* re-defined as a `def` (fork **P3-1-A**: it would be a third
  encoding of `⟨v⟩^σ`, after `mixedBracket ^ σ` and `sobolevWeight`).  Item 7,
  `velocityBracket_rpow_natCast`, is the **spelling bridge**: the source states every weight
  statement at the real exponent `(m : ℝ)`, this repo at the natural exponent `2 * m`, and every
  item from 8 onward is in the repo's npow spelling.
* the **`× ‖a‖²` pointwise two-sided bound** (items 8–9) — `Words.lean` has the bare form (25.9)
  but not the one multiplied by a scalar amplitude, which is the form the `L²` reading consumes;
* the **`∫⁻` form over an arbitrary measure space** (items 10–11).

## Deliberate generality of items 10–11

`lintegral_momentSq_mul_norm_sq_comparable` is stated over an **arbitrary** measure space
`(Z, μ)`, with **no** measurability hypothesis on `vel` or `g` (both halves go through
`lintegral_mono`, which is pointwise), and no Schwartz hypotheses.  This is *deliberately wider*
than the repo's other integrated moment statement, `momentEquivalence` (item 25.20): that one is
a Bochner statement welded to `cylinderMeasure d n` and carrying Schwartz-coefficient hypotheses.
Neither implies the other, and a future reader must not "simplify" one into the other.

## Not formalized

The source's `exists_velocityPolynomialComparable` (its only *first-power* moment comparability)
is **not carried over** (fork **P3-2-A**): it has no consumer anywhere in the source corpus, and
every downstream use of moments is the squared / `L²` one, which is item 25.9.

## Main declarations

* `velocityBracket_nonneg`, `abs_apply_le_velocityBracket`, `velocityBracket_le_one_add_norm`
  (items 1–3) — the elementary bracket bounds the later Phase-3 slices cite by name.
* `velocityBracket_rpow_pos`, `velocityBracket_rpow_nonneg`, `one_le_velocityBracket_rpow`,
  `velocityBracket_rpow_natCast` (items 4–7) — the `rpow` weight API and the spelling bridge.
* `sum_norm_sq_wordMonomial_mul` (item 8) — `∑_j ‖v^j · a‖² = M_m(v) ‖a‖²`.
* `momentSq_mul_norm_sq_comparable` (item 9) — the pointwise `× ‖a‖²` two-sided bound.
* **`lintegral_momentSq_mul_norm_sq_comparable`** (item 10) and
  **`lintegral_sum_norm_sq_wordMonomial_mul_comparable`** (item 11) — the two headline theorems.
  Item 10 is the workhorse; item 11 is the one whose integrand reads letter for letter like the
  source's `∑_α ‖v^α · f‖²` (word-indexed).
* `measurable_velocityBracket_rpow` (item 12) — a helper for later Phase-3 slices.
  `continuous_velocityBracket` (item 12a) lives in `Words.lean` instead (already needed there by
  `LineTrace/Marginal.lean`; not re-declared here to avoid a duplicate-name collision).
-/

namespace CylinderFourier

variable {n : ℕ}

/-! ## Items 1–3 — elementary bracket bounds -/

/-- **Item 1.**  The velocity bracket is nonnegative.  (Source: `velocityBracket_nonneg`.) -/
theorem velocityBracket_nonneg (v : EuclideanSpace ℝ (Fin n)) : 0 ≤ velocityBracket v :=
  (velocityBracket_pos v).le

/-- **Item 2.**  Every coordinate is dominated by the bracket: `|v i| ≤ ⟨v⟩`.

(Source: `abs_coord_le_velocityBracket`.)  One-line composition of `abs_apply_le_norm` with
`norm_le_mixedBracket` (item 18.16) — no re-derivation. -/
theorem abs_apply_le_velocityBracket (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v i| ≤ velocityBracket v :=
  (abs_apply_le_norm v i).trans (norm_le_mixedBracket (0 : Fin 0 → ℤ) v)

/-- **Item 3.**  `⟨v⟩ ≤ 1 + ‖v‖`.

The source's `velocityBracket_le_one_add_abs_sum` bounds `⟨v⟩` by `1 + ∑ᵢ |vᵢ|`; this is the
sharper Euclidean-norm version, since `‖v‖ ≤ ∑ᵢ |vᵢ|`.  Only the norm version has downstream
use. -/
theorem velocityBracket_le_one_add_norm (v : EuclideanSpace ℝ (Fin n)) :
    velocityBracket v ≤ 1 + ‖v‖ := by
  have hnn : (0 : ℝ) ≤ ‖v‖ := norm_nonneg v
  have harg : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖) ^ 2 := by nlinarith
  calc velocityBracket v = Real.sqrt (1 + ‖v‖ ^ 2) := velocityBracket_eq_sqrt v
    _ ≤ Real.sqrt ((1 + ‖v‖) ^ 2) := Real.sqrt_le_sqrt harg
    _ = 1 + ‖v‖ := Real.sqrt_sq (by positivity)

/-! ## Items 4–7 — the `rpow` weight API and the spelling bridge -/

/-- **Item 4.**  `0 < ⟨v⟩^σ` for every real `σ` — the velocity instance of item 18.18.

This is the source's `velocityWeight_nonneg`/`velocityWeight_nat_nonneg`, **strengthened** from
`0 ≤` to `0 <`, which `mixedBracket_rpow_pos` gives for free.  Per fork **P3-1-A** there is no
`velocityWeight` `def`: `⟨v⟩ ^ σ` is written out. -/
theorem velocityBracket_rpow_pos (σ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    0 < velocityBracket v ^ σ :=
  mixedBracket_rpow_pos σ (0 : Fin 0 → ℤ) v

/-- **Item 5.**  `0 ≤ ⟨v⟩^σ` for every real `σ` (the source's `velocityWeight_nonneg`). -/
theorem velocityBracket_rpow_nonneg (σ : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ velocityBracket v ^ σ :=
  (velocityBracket_rpow_pos σ v).le

/-- **Item 6.**  `1 ≤ ⟨v⟩^σ` for `0 ≤ σ` — the weight-domination lemma the source lacks. -/
theorem one_le_velocityBracket_rpow {σ : ℝ} (hσ : 0 ≤ σ) (v : EuclideanSpace ℝ (Fin n)) :
    1 ≤ velocityBracket v ^ σ :=
  one_le_mixedBracket_rpow hσ (0 : Fin 0 → ℤ) v

/-- **Item 7.  The spelling bridge**: `⟨v⟩ ^ (m : ℝ) = ⟨v⟩ ^ m`.

The source states every weight statement at the **real** exponent (`velocityWeight (m : ℝ)`),
this repo at the **natural** exponent (`velocityBracket v ^ (2 * m)`).  This is the one rewrite
that connects the two spellings; every item below is stated in the repo's npow spelling, so that
`positivity`/`gcongr` keep working. -/
theorem velocityBracket_rpow_natCast (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    velocityBracket v ^ (m : ℝ) = velocityBracket v ^ m :=
  Real.rpow_natCast _ m

/-! ## Items 8–9 — the pointwise `× ‖a‖²` statements -/

/-- **Item 8.**  The `L²` reading of the moment sum, in one identity:

`∑_{N ≤ m} ∑_{j : Fin N → Fin n} ‖v^j · a‖² = M_m(v) · ‖a‖²`.

(Source: `velocityMonomial_norm_sq_sum_eq`, built on `velocityMonomial_complex_norm_sq`.)  The
termwise step is `‖(r : ℂ) · a‖² = r² ‖a‖²`; word-indexed (weakening (k)). -/
theorem sum_norm_sq_wordMonomial_mul (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) (a : ℂ) :
    (∑ N ∈ Finset.range (m + 1), ∑ j : Fin N → Fin n,
        ‖((wordMonomial j v : ℝ) : ℂ) * a‖ ^ 2) = momentSq m v * ‖a‖ ^ 2 := by
  rw [momentSq_mul]
  refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun j _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **Item 9.  The pointwise `× ‖a‖²` comparability** (source:
`velocityWeightedL2IntegrandComparable`):

`2^{-m} (⟨v⟩^{2m} ‖a‖²) ≤ M_m(v) ‖a‖² ≤ ⟨v⟩^{2m} ‖a‖²`.

Both constants are **exhibited** (`2^{-m}` and `1`, fork **P3-3-A**), where the source only
asserts `∃ c C, 0 < c ∧ 0 < C ∧ …` with `c = K⁻¹`, `K = (n+1)^{2m} · max(1, |𝓐_{n,m}|)` and
`C = max(1, |𝓐_{n,m}|)`; so this is strictly stronger than the source apart from the word
indexing (weakening (k)).  No hypothesis on `a`: at `a = 0` both sides are `0`. -/
theorem momentSq_mul_norm_sq_comparable (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) (a : ℂ) :
    (2 : ℝ) ^ (-(m : ℤ)) * (velocityBracket v ^ (2 * m) * ‖a‖ ^ 2) ≤ momentSq m v * ‖a‖ ^ 2
      ∧ momentSq m v * ‖a‖ ^ 2 ≤ velocityBracket v ^ (2 * m) * ‖a‖ ^ 2 := by
  refine ⟨?_, mul_le_mul_of_nonneg_right (momentSq_le m v) (sq_nonneg _)⟩
  calc (2 : ℝ) ^ (-(m : ℤ)) * (velocityBracket v ^ (2 * m) * ‖a‖ ^ 2)
      = ((2 : ℝ) ^ (-(m : ℤ)) * velocityBracket v ^ (2 * m)) * ‖a‖ ^ 2 := by ring
    _ ≤ momentSq m v * ‖a‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_momentSq m v) (sq_nonneg _)

/-! ## Items 10–11 — the `∫⁻` form over an arbitrary measure space -/

/-- **Item 10.  The `∫⁻` moment comparability, over an arbitrary measure space** (source:
`velocityWeightedL2SquareFunctionalComparable`):

`2^{-m} ∫⁻ ⟨v(z)⟩^{2m}‖g z‖² ≤ ∫⁻ M_m(v z)‖g z‖² ≤ ∫⁻ ⟨v(z)⟩^{2m}‖g z‖²`.

**No measurability hypothesis** on `vel` or `g` — both halves are `lintegral_mono`, which is
pointwise, exactly as in the source.  The constants are exhibited (`2^{-m}`, and `1` on the
upper side, which therefore loses its constant entirely) where the source has `∃ c C`.

Deliberately more general than `momentEquivalence` (item 25.20), which is a Bochner statement at
`cylinderMeasure d n` with Schwartz-coefficient hypotheses: neither implies the other. -/
theorem lintegral_momentSq_mul_norm_sq_comparable {Z : Type*} [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (m : ℕ) (vel : Z → EuclideanSpace ℝ (Fin n)) (g : Z → ℂ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)))
        * (∫⁻ z, ENNReal.ofReal (velocityBracket (vel z) ^ (2 * m) * ‖g z‖ ^ 2) ∂μ)
        ≤ (∫⁻ z, ENNReal.ofReal (momentSq m (vel z) * ‖g z‖ ^ 2) ∂μ)
      ∧ (∫⁻ z, ENNReal.ofReal (momentSq m (vel z) * ‖g z‖ ^ 2) ∂μ)
        ≤ ∫⁻ z, ENNReal.ofReal (velocityBracket (vel z) ^ (2 * m) * ‖g z‖ ^ 2) ∂μ := by
  constructor
  · calc ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)))
          * (∫⁻ z, ENNReal.ofReal (velocityBracket (vel z) ^ (2 * m) * ‖g z‖ ^ 2) ∂μ)
        ≤ ∫⁻ z, ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)))
            * ENNReal.ofReal (velocityBracket (vel z) ^ (2 * m) * ‖g z‖ ^ 2) ∂μ :=
          MeasureTheory.lintegral_const_mul_le _ _
      _ ≤ ∫⁻ z, ENNReal.ofReal (momentSq m (vel z) * ‖g z‖ ^ 2) ∂μ := by
          refine MeasureTheory.lintegral_mono fun z => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal
            (momentSq_mul_norm_sq_comparable m (vel z) (g z)).1
  · exact MeasureTheory.lintegral_mono fun z =>
      ENNReal.ofReal_le_ofReal (momentSq_mul_norm_sq_comparable m (vel z) (g z)).2

/-- **Item 11.  The `∫⁻` moment comparability with the source's literal integrand** (source:
`velocityWeightedL2SquareFunctionalComparable`, literal-integrand form).

Item 10 is the workhorse; **this** is the statement whose integrand reads letter for letter like
the source's `∑_α ‖v^α · f‖²`, with the multi-index sum over `𝓐_{n,m}` replaced by the sum over
coordinate words of length `≤ m` (weakening (k)).  Obtained from item 10 by rewriting with item
8; constants exhibited rather than existential. -/
theorem lintegral_sum_norm_sq_wordMonomial_mul_comparable {Z : Type*} [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (m : ℕ) (vel : Z → EuclideanSpace ℝ (Fin n)) (g : Z → ℂ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ)))
        * (∫⁻ z, ENNReal.ofReal (velocityBracket (vel z) ^ (2 * m) * ‖g z‖ ^ 2) ∂μ)
        ≤ (∫⁻ z, ENNReal.ofReal (∑ N ∈ Finset.range (m + 1), ∑ j : Fin N → Fin n,
            ‖((wordMonomial j (vel z) : ℝ) : ℂ) * g z‖ ^ 2) ∂μ)
      ∧ (∫⁻ z, ENNReal.ofReal (∑ N ∈ Finset.range (m + 1), ∑ j : Fin N → Fin n,
            ‖((wordMonomial j (vel z) : ℝ) : ℂ) * g z‖ ^ 2) ∂μ)
        ≤ ∫⁻ z, ENNReal.ofReal (velocityBracket (vel z) ^ (2 * m) * ‖g z‖ ^ 2) ∂μ := by
  simp_rw [sum_norm_sq_wordMonomial_mul]
  exact lintegral_momentSq_mul_norm_sq_comparable μ m vel g

/-! ## Item 12 — helpers for later Phase-3 slices -/

/- **Item 12a**, the velocity bracket's continuity, is already available as
`CylinderFourier.continuous_velocityBracket` (`Words.lean`) — not re-declared here. A first draft
of this file duplicated it under the identical name, a latent collision caught in audit (neither
file imports the other, so both compiled, but the name became import-order-dependent once
something imported both); centralized in `Words.lean` instead, since both this file and
`LineTrace/Marginal.lean` already depend on it. -/

/-- **Item 12.**  Every real power of the velocity bracket is measurable (item 23.26 at position
dimension `0`). -/
theorem measurable_velocityBracket_rpow (σ : ℝ) :
    Measurable fun v : EuclideanSpace ℝ (Fin n) => velocityBracket v ^ σ :=
  measurable_mixedBracket_rpow σ (0 : Fin 0 → ℤ)

end CylinderFourier
