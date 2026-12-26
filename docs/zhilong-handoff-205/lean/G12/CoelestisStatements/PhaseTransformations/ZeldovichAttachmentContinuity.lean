import CoelestisStatements.PhaseTransformations.BeckerDoringZeldovichLimit

/-!
# PT-06 · The attachment profile must be continuous at the critical size

Theory: weighted discrete Laplace sum behind the Zeldovich limit of the Becker–Döring flux, with
attachment coefficients `β_n = β* b(n/n*)`.

Result: take `b(1) = 1` and `b(s) = 2` for `s ≠ 1`, and let `n* = k` run through the positive
integers. Every hypothesis of `tendsto_nucleationShape_lattice_sum_weighted` except
`ContinuousAt b 1` holds (`b ≥ 1`, `b(1) = 1`, sink at `2 n*`), while the normalized sum tends to
`1/2` instead of `1`; the steady flux is then asymptotically twice the Zeldovich value.

Proof idea: only the single term `n = n*` differs from `1/2` times the constant-attachment sum;
that term is `1` and is killed by the prefactor `√(κ/(π k))`.
Catalogue id: PT-06. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Filter Topology Finset

namespace Coelestis.PhaseTransformations

/-- Attachment profile equal to `1` at the critical size and `2` elsewhere. -/
noncomputable def isolatedAttachment (s : ℝ) : ℝ := if s = 1 then 1 else 2

/-- The profile satisfies the normalization and lower-bound hypotheses. -/
theorem isolatedAttachment_hypotheses :
    isolatedAttachment 1 = 1 ∧
      ∀ s : ℝ, 0 < s → 1 * (min s 1) ^ (0 : ℝ) ≤ isolatedAttachment s := by
  sorry

/-- For `k ≥ 1` the weighted sum is half the constant-attachment sum plus `1/2`. -/
theorem isolatedAttachment_sum (κ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Ico 1 (2 * k), Real.exp (-(κ * k * nucleationShape ((n : ℝ) / k))) /
        isolatedAttachment ((n : ℝ) / k) =
      (∑ n ∈ Ico 1 (2 * k), Real.exp (-(κ * k * nucleationShape ((n : ℝ) / k)))) / 2 + 1 / 2 := by
  sorry

/-- **Continuity at the critical size is necessary**: the normalized sum tends to `1/2`. -/
theorem tendsto_isolatedAttachment_sum {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun k : ℕ => Real.sqrt (κ / (Real.pi * k)) *
      ∑ n ∈ Ico 1 (2 * k), Real.exp (-(κ * k * nucleationShape ((n : ℝ) / k))) /
        isolatedAttachment ((n : ℝ) / k)) atTop (𝓝 (1 / 2)) := by
  sorry

/-- The profile is not continuous at the critical size, as it must be. -/
theorem isolatedAttachment_not_continuousAt : ¬ ContinuousAt isolatedAttachment 1 := by
  sorry

end Coelestis.PhaseTransformations
