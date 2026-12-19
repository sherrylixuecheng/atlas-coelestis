import Coelestis.CriticalPhenomena.XYFreeBoxDecay
import Coelestis.CriticalPhenomena.PlanarXYDiamond

/-!
# CP-22 · Explicit high-temperature interval for the diamond test

Each point of the radius-2n diamond has square distance at least n.
The finite test therefore succeeds for every sufficiently large radius
when 0 < β < 1/4. This lower bound on a finite test endpoint does not
assert finiteness or identify the physical transition.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.CriticalPhenomena.XYFourier

theorem diamond_high_temperature_bound {β : ℝ} (hb : 0 ≤ β) (hu : 4 * β ≤ 1)
    {n m : ℕ} (hn : 0 < n) (hm : 2*n ≤ m) :
    planarXYDiamondSum m n β ≤ 8 * (n:ℝ) * (4*β)^n := by
  unfold planarXYDiamondSum
  calc
    _ ≤ ∑ _ ∈ planarXYDiamond n, (4 * β)^n := by
      apply Finset.sum_le_sum
      intro z hz
      have inside := planarXYDiamond_subset_box hn hm hz
      have sumRadius := (planarXYDiamond_mem hn z).mp hz
      have radius : n ≤ planarXYRadius (0,0) z := by
        simp [planarXYRadius]
        omega
      apply (le_abs_self _).trans
      exact (box_decay (by simp [planarXYBox]) inside hb).trans
        (pow_le_pow_of_le_one (by positivity) hu radius)
    _ = _ := by simp [Finset.sum_const, planarXYDiamond_card, nsmul_eq_mul, Nat.cast_mul]

theorem diamond_high_temperature_interval :
    Ioo (0:ℝ) (1/4) ⊆ planarXYSubunit := by
  intro β hβ
  have hq : 4 * β < 1 := by linarith [hβ.2]
  have growth := (tendsto_pow_const_mul_const_pow_of_lt_one 1
    (show 0 ≤ 4 * β by positivity [hβ.1]) hq).const_mul 8
  have eventual : ∀ᶠ n : ℕ in atTop, 8 * (n : ℝ) * (4 * β)^n < 1 := by
    simpa only [pow_one, mul_zero, mul_assoc] using
      growth.eventually (gt_mem_nhds (show (8 : ℝ) * 0 < 1 by norm_num))
  obtain ⟨n, hn⟩ := eventually_atTop.mp eventual
  let r := max n 1
  have hr : 0 < r := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine ⟨hβ.1, r, 2*r, hr, le_rfl, ?_⟩
  exact (diamond_high_temperature_bound hβ.1.le hq.le hr le_rfl).trans_lt
    (hn _ (le_max_left _ _))

theorem diamond_endpoint_lower (h : BddAbove planarXYSubunit) :
    (1:ℝ)/4 ≤ sSup planarXYSubunit := by
  rw [← csSup_Ioo (show (0 : ℝ) < 1/4 by norm_num)]
  exact csSup_le (Set.nonempty_Ioo.mpr (by norm_num)) fun β hβ =>
    le_csSup h (diamond_high_temperature_interval hβ)

theorem free_exponential_regime {β : ℝ} (hb : 0 < β) (hu : β < 1/4) :
    ∃ c : ℝ, 0 < c ∧ ∀ x y, |FreeXY.freeCorrelation β x y| ≤
      Real.exp (-c * planarXYRadius x y) := by
  have positive : 0 < 4*β := mul_pos (by norm_num) hb
  have below : 4 * β < 1 := by linarith
  refine ⟨Real.log (4 * β)⁻¹, Real.log_pos ((one_lt_inv₀ positive).mpr below), ?_⟩
  intro x y
  calc
    _ ≤ (4 * β)^planarXYRadius x y := free_high_temperature_decay hb.le x y
    _ = _ := by
      rw [Real.log_inv, neg_neg,
        mul_comm (Real.log (4 * β)) (planarXYRadius x y : ℝ),
        Real.exp_natCast_mul, Real.exp_log positive]

end Coelestis.CriticalPhenomena.XYFourier
