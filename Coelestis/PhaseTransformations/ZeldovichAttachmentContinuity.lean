import Coelestis.PhaseTransformations.BeckerDoringZeldovichLimit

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
  refine ⟨if_pos rfl, fun s _ => ?_⟩
  rw [Real.rpow_zero, mul_one]
  unfold isolatedAttachment
  split_ifs <;> norm_num

private theorem nucleationShape_one : nucleationShape 1 = 0 := by
  unfold nucleationShape
  rw [Real.one_rpow]
  norm_num

/-- For `k ≥ 1` the weighted sum is half the constant-attachment sum plus `1/2`. -/
theorem isolatedAttachment_sum (κ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ n ∈ Ico 1 (2 * k), Real.exp (-(κ * k * nucleationShape ((n : ℝ) / k))) /
        isolatedAttachment ((n : ℝ) / k) =
      (∑ n ∈ Ico 1 (2 * k), Real.exp (-(κ * k * nucleationShape ((n : ℝ) / k)))) / 2 + 1 / 2 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hTerm : ∀ n ∈ Ico 1 (2 * k), Real.exp (-(κ * k * nucleationShape ((n : ℝ) / k))) /
      isolatedAttachment ((n : ℝ) / k) =
        Real.exp (-(κ * k * nucleationShape ((n : ℝ) / k))) / 2 +
          (if n = k then (1 / 2 : ℝ) else 0) := by
    intro n _
    by_cases hnk : n = k
    · subst hnk
      rw [div_self hkR, nucleationShape_one, if_pos rfl]
      simp only [isolatedAttachment, if_true, mul_zero, neg_zero, Real.exp_zero]
      norm_num
    · have hne : (n : ℝ) / k ≠ 1 := by
        intro h
        rw [div_eq_one_iff_eq hkR] at h
        exact hnk (Nat.cast_injective h)
      rw [if_neg hnk, add_zero, isolatedAttachment, if_neg hne]
  rw [sum_congr rfl hTerm, sum_add_distrib, ← sum_div]
  congr 1
  rw [sum_ite_eq' (Ico 1 (2 * k)) k (fun _ => (1 / 2 : ℝ)),
    if_pos (mem_Ico.mpr ⟨hk, by omega⟩)]

/-- **Continuity at the critical size is necessary**: the normalized sum tends to `1/2`. -/
theorem tendsto_isolatedAttachment_sum {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun k : ℕ => Real.sqrt (κ / (Real.pi * k)) *
      ∑ n ∈ Ico 1 (2 * k), Real.exp (-(κ * k * nucleationShape ((n : ℝ) / k))) /
        isolatedAttachment ((n : ℝ) / k)) atTop (𝓝 (1 / 2)) := by
  have hMain := tendsto_nucleationShape_lattice_sum (κ := κ) (c := 2) hκ one_lt_two
    (ν := fun k : ℕ => (k : ℝ)) (M := fun k : ℕ => 2 * k) tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun k => by simp)
  have hPrefactor : Tendsto (fun k : ℕ => Real.sqrt (κ / (Real.pi * k))) atTop (𝓝 0) := by
    have hInner : Tendsto (fun k : ℕ => κ / (Real.pi * k)) atTop (𝓝 0) :=
      Tendsto.const_div_atTop
        (Tendsto.const_mul_atTop Real.pi_pos tendsto_natCast_atTop_atTop) κ
    have hRoot := hInner.sqrt
    rwa [Real.sqrt_zero] at hRoot
  have hSum := (hMain.div_const 2).add (hPrefactor.div_const 2)
  rw [zero_div, add_zero] at hSum
  apply hSum.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [isolatedAttachment_sum κ hk]
  ring

/-- The profile is not continuous at the critical size, as it must be. -/
theorem isolatedAttachment_not_continuousAt : ¬ ContinuousAt isolatedAttachment 1 := by
  intro h
  have hOne : isolatedAttachment 1 = 1 := if_pos rfl
  have hNear : ∀ᶠ s in 𝓝 (1 : ℝ), isolatedAttachment s < 3 / 2 := by
    apply h.eventually_lt_const
    rw [hOne]
    norm_num
  obtain ⟨s, hs, hs1⟩ := ((hNear.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ))).exists
  have hne : s ≠ 1 := ne_of_gt hs1
  rw [isolatedAttachment, if_neg hne] at hs
  norm_num at hs

end Coelestis.PhaseTransformations
