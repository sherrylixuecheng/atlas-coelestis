import Mathlib

/-!
# CD-09 · Opposite-twist energy estimate on a ring

For nearest-neighbor spin exchange, the real and imaginary parts of each
oriented hopping expectation are c and s, including the coupling. The
diagonal terms are unchanged by either twist. A uniform bound on |c| yields
an excitation estimate proportional to 1/N even when the spin current is
nonzero. Identifying these energies with orthogonal trial states of an
operator and the variational inequality are explicit inputs to the gap bound.
Averaging the two opposite twists cancels the current term.
-/

set_option autoImplicit false
namespace Coelestis.CondensedMatter
open scoped Topology

noncomputable def twistExchange {N : ℕ} (c s : Fin N → ℝ) (θ : ℝ) : ℝ :=
  ∑ j, (Real.cos θ * c j - Real.sin θ * s j)

/-- At least one direction of the fundamental twist costs at most 2π²B/N. -/
theorem lsm_min_twist_cost {N : ℕ} (hN : 0 < N) (c s : Fin N → ℝ) (B : ℝ)
    (hb : ∀ j, |c j| ≤ B) :
    let θ := 2 * Real.pi / N
    min (twistExchange c s θ) (twistExchange c s (-θ)) - twistExchange c s 0 ≤
      2 * Real.pi ^ 2 * B / N := by
  let θ := 2 * Real.pi / N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb ⟨0, hN⟩)
  have hcos : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
    have h := Real.cos_two_mul_eq_one_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    rw [h]
    nlinarith [show Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 from Real.sin_sq_le_sq]
  have hsum : -(∑ j, c j) ≤ N * B := by
    rw [← Finset.sum_neg_distrib]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => (neg_le_abs (c j)).trans (hb j))
  have he : (twistExchange c s θ + twistExchange c s (-θ)) / 2 -
      twistExchange c s 0 = (1 - Real.cos θ) * -(∑ j, c j) := by
    simp only [twistExchange, Real.cos_neg, Real.sin_neg, Real.cos_zero, Real.sin_zero,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hu := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr (Real.cos_le_one θ))
  have hv := mul_le_mul_of_nonneg_right hcos (mul_nonneg hn.le hB)
  have ha : θ ^ 2 / 2 * (N * B) = 2 * Real.pi ^ 2 * B / N := by
    unfold θ
    field_simp
    <;> ring
  change min (twistExchange c s θ) (twistExchange c s (-θ)) - _ ≤ _
  linarith [min_le_left (twistExchange c s θ) (twistExchange c s (-θ)),
    min_le_right (twistExchange c s θ) (twistExchange c s (-θ))]

/-- A uniform positive lower gap is impossible along unbounded ring sizes
when both orthogonal trial-state variational bounds hold. -/
theorem lsm_gap_tendsto_zero (gap : ℕ → ℝ) (B : ℝ)
    (c s : ∀ N, Fin N → ℝ) (hb : ∀ N j, |c N j| ≤ B)
    (hg : ∀ N, 0 ≤ gap N)
    (hvar : ∀ N : ℕ, 0 < N → ∀ θ : ℝ, |θ| = 2 * Real.pi / N →
      gap N ≤ twistExchange (c N) (s N) θ - twistExchange (c N) (s N) 0) :
    Filter.Tendsto gap Filter.atTop (𝓝 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall hg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi ^ 2 * B))
  filter_upwards [Filter.eventually_gt_atTop 0] with N hn
  let θ := 2 * Real.pi / N
  have ht : |θ| = θ := abs_of_pos (by unfold θ; positivity)
  have h := lsm_min_twist_cost hn (c N) (s N) B (hb N)
  refine le_trans ?_ h
  rw [le_sub_iff_add_le, le_min_iff]
  exact ⟨le_sub_iff_add_le.mp (hvar N hn θ ht),
    le_sub_iff_add_le.mp (hvar N hn (-θ) ((abs_neg θ).trans ht))⟩

end Coelestis.CondensedMatter
