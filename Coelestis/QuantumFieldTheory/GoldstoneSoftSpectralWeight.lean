import Coelestis.QuantumFieldTheory.GoldstoneSoftExcitations

/-!
# QF-11 · Finite-volume Goldstone soft spectral weight

The indices enumerate positive-energy excitations in a finite volume, and
the two overlaps are the charge and order-parameter matrix elements, with
conjugation absorbed into the second overlap. A persistent connected
pairing, uniformly bounded charge and field strengths, and a vanishing
charge first energy moment give a lower bound on the field strength below
each positive cutoff. Split the pairing at the cutoff, bound the upper
part by the first moment, and apply Cauchy–Schwarz to the lower part.

The spectral data and sum-rule hypotheses are explicit. This estimate
does not construct an infinite-volume spectral measure or a relativistic
one-particle pole. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.QuantumFieldTheory

/-- If the high-energy pairing is controlled by an error budget `r`, the
low-energy charge and field strengths have product at least `(b - r)^2`. -/
theorem goldstone_soft_weight_product_bound {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (q a : ι → ℂ) {δ b r : ℝ} (hδ : 0 < δ)
    (hE : ∀ i, 0 ≤ E i) (hr : 0 ≤ r) (hrb : r ≤ b)
    (hpair : b ≤ ‖∑ i, q i * a i‖)
    (hmoment : (∑ i, E i * ‖q i‖ ^ 2) * (∑ i, ‖a i‖ ^ 2) ≤ δ * r ^ 2) :
    (b - r) ^ 2 ≤
      (∑ i ∈ Finset.univ.filter (fun i => E i < δ), ‖q i‖ ^ 2) *
        ∑ i ∈ Finset.univ.filter (fun i => E i < δ), ‖a i‖ ^ 2 := by
  let soft := Finset.univ.filter (fun i => E i < δ)
  let qHard := fun i => if E i < δ then (0 : ℂ) else q i
  have hgap (i : ι) (hi : qHard i * a i ≠ 0) : δ ≤ E i := by
    apply le_of_not_gt
    intro hsoft
    exact hi (by simp [qHard, hsoft])
  have hHardMoment : (∑ i, E i * ‖qHard i‖ ^ 2) ≤ ∑ i, E i * ‖q i‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : E i < δ
    · simpa [qHard, hi] using mul_nonneg (hE i) (sq_nonneg ‖q i‖)
    · simp [qHard, hi]
  have hHardSq : δ * ‖∑ i, qHard i * a i‖ ^ 2 ≤ δ * r ^ 2 :=
    (goldstone_joint_gap_bound E qHard a hδ hE hgap).trans
      ((mul_le_mul_of_nonneg_right hHardMoment
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hmoment)
  have hHard : ‖∑ i, qHard i * a i‖ ≤ r :=
    le_of_sq_le_sq (le_of_mul_le_mul_left hHardSq hδ) hr
  have hsplit : (∑ i, q i * a i) = (∑ i ∈ soft, q i * a i) + ∑ i, qHard i * a i := by
    rw [show soft = Finset.univ.filter (fun i => E i < δ) from rfl,
      Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : E i < δ <;> simp [qHard, hi]
  have hSoft : b - r ≤ ‖∑ i ∈ soft, q i * a i‖ := by
    rw [hsplit] at hpair
    exact sub_le_iff_le_add.mpr ((hpair.trans (norm_add_le _ _)).trans
      (add_le_add le_rfl hHard))
  have hSoftCS : ‖∑ i ∈ soft, q i * a i‖ ≤ ∑ i ∈ soft, ‖q i‖ * ‖a i‖ := by
    simpa only [norm_mul] using norm_sum_le soft (fun i => q i * a i)
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hrb) (hSoft.trans hSoftCS) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq soft (fun i => ‖q i‖) (fun i => ‖a i‖))

/-- For a charge strength bound `K` and pairing floor `b`, every bound below
`b^2 / K` holds eventually for the field strength strictly below the cutoff. -/
theorem goldstone_eventually_soft_field_weight {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ) (q a : ∀ n, ι n → ℂ) {b K M : ℝ}
    (hb : 0 < b) (hK : 0 < K) (hE : ∀ n i, 0 < E n i)
    (hpair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hcharge : ∀ᶠ n in atTop, (∑ i, ‖q n i‖ ^ 2) ≤ K)
    (hfield : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hmoment : Tendsto (fun n => ∑ i, E n i * ‖q n i‖ ^ 2) atTop (𝓝 0))
    {δ c : ℝ} (hδ : 0 < δ) (hc : c < b ^ 2 / K) :
    ∀ᶠ n in atTop, c ≤ ∑ i ∈ Finset.univ.filter (fun i => E n i < δ), ‖a n i‖ ^ 2 := by
  by_cases hc0 : c ≤ 0
  · exact Eventually.of_forall fun _ => hc0.trans (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hKc : 0 ≤ K * c := mul_nonneg hK.le (le_of_not_ge hc0)
  have hKcLt : K * c < b ^ 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hK).mp hc
  let r := b - Real.sqrt (K * c)
  have hr : 0 < r := sub_pos.mpr ((Real.sqrt_lt hKc hb.le).mpr hKcLt)
  have hrb : r ≤ b := sub_le_self _ (Real.sqrt_nonneg _)
  have hrSq : (b - r) ^ 2 = K * c := by
    rw [show b - r = Real.sqrt (K * c) by dsimp [r]; ring, Real.sq_sqrt hKc]
  have hvanish := hmoment.mul_const M
  rw [zero_mul] at hvanish
  filter_upwards [hpair, hcharge, hfield, hvanish.eventually (gt_mem_nhds
    (show 0 < δ * r ^ 2 by positivity))] with n hp hq ha hsmall
  have hmomentBound : (∑ i, E n i * ‖q n i‖ ^ 2) * (∑ i, ‖a n i‖ ^ 2) ≤ δ * r ^ 2 :=
    (mul_le_mul_of_nonneg_left ha
      (Finset.sum_nonneg fun i _ => mul_nonneg (hE n i).le (sq_nonneg _))).trans hsmall.le
  have hproduct := goldstone_soft_weight_product_bound (E n) (q n) (a n) hδ
    (fun i => (hE n i).le) hr.le hrb hp hmomentBound
  rw [hrSq] at hproduct
  have hsoftCharge : (∑ i ∈ Finset.univ.filter (fun i => E n i < δ), ‖q n i‖ ^ 2) ≤ K :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ =>
      sq_nonneg _)).trans hq
  exact le_of_mul_le_mul_left
    (hproduct.trans (mul_le_mul_of_nonneg_right hsoftCharge
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))) hK

end Coelestis.QuantumFieldTheory
