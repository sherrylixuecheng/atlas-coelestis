import Coelestis.CriticalPhenomena.MerminWagnerSquareFixedField
import Coelestis.CriticalPhenomena.MerminWagnerSpinHalfTorus

/-!
# Joint zero-field and volume limit on the spin-half square torus (CP-11)

The logarithmic shell estimate has infrared scale `b + 2q²` before
any comparison between field `b` and mesh spacing `q`. As both
parameters vanish, the infrared sum diverges with no condition on
their relative rates. The square-torus finite Gibbs budget gives
vanishing magnetization on every positive field sequence tending
to zero as the side length tends to infinity.

The spin-half Hamiltonian, finite energy basis and normalization
are those of CP-91. No result for higher spin is used here.
-/

open Filter Set
open scoped Topology

namespace Coelestis.CriticalPhenomena

set_option autoImplicit false

/-- The infrared scale is the sum of field and the squared mesh scale,
so a uniform estimate applies on either side of their crossover. -/
theorem mw_square_joint_log_lower (N : ℕ) (q b : ℝ) (hq : 0 < q) (hb : 0 < b)
    (hcut : 1 ≤ q * ((N + 1 : ℕ) : ℝ)) :
    -Real.log (b + 2 * q ^ 2) ≤ 6 * q ^ 2 * merminWagnerSquareModes N q b := by
  have hSq := pow_le_pow_left₀ zero_le_one hcut 2
  have hLog : 0 ≤ Real.log (b + 2 * (q * ((N + 1 : ℕ) : ℝ)) ^ 2) :=
    Real.log_nonneg (by linarith only [hSq, hb])
  refine le_trans ?_ (mw_square_telescoping N q b hq hb)
  linarith only [hLog]

/-- Any joint vanishing field and mesh sequence forces an order parameter
satisfying a uniform square-mesh infrared budget to vanish. -/
theorem mw_square_joint_limit_of_budget (q b m : ℕ → ℝ) (K : ℝ)
    (hq : Tendsto q atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (hBudget : ∀ᶠ n in atTop, 0 < q n ∧ 0 < b n ∧
      1 ≤ q n * ((n + 1 : ℕ) : ℝ) ∧
      (m n) ^ 2 * ((q n) ^ 2 * merminWagnerSquareModes n (q n) (b n)) ≤ K) :
    Tendsto m atTop (𝓝 0) := by
  let c (n : ℕ) := b n + 2 * (q n) ^ 2
  have hc : Tendsto c atTop (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨?_, ?_⟩
    · simpa only [c, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using
        hb.add ((hq.pow 2).const_mul (2 : ℝ))
    · filter_upwards [hBudget] with n hn
      change 0 < b n + 2 * (q n) ^ 2
      exact add_pos_of_pos_of_nonneg hn.2.1 (by positivity)
  have hLog : Tendsto (fun n => Real.log (c n)) atTop atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hc
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  let C := max 0 (6 * K / δ ^ 2)
  have hLarge : ∀ᶠ n in atTop, C < -Real.log (c n) := by
    filter_upwards [hLog.eventually (eventually_lt_atBot (-C))] with n hn
    change Real.log (c n) < -C at hn
    linarith only [hn]
  filter_upwards [hBudget, hLarge] with n ⟨hqₙ, hbₙ, hcut, hk⟩ hC
  have hSign : 0 < -Real.log (c n) := (le_max_left _ _).trans_lt hC
  have hUpper : (m n) ^ 2 * (-Real.log (c n)) ≤ 6 * K := by
    calc
      _ ≤ (m n) ^ 2 * (6 * (q n) ^ 2 * merminWagnerSquareModes n (q n) (b n)) :=
        mul_le_mul_of_nonneg_left (mw_square_joint_log_lower n (q n) (b n) hqₙ hbₙ hcut)
          (sq_nonneg _)
      _ = 6 * ((m n) ^ 2 * ((q n) ^ 2 * merminWagnerSquareModes n (q n) (b n))) := by ring
      _ ≤ 6 * K := mul_le_mul_of_nonneg_left hk (by norm_num)
  have hBelow : 6 * K < δ ^ 2 * (-Real.log (c n)) := by
    have hRat : 6 * K / δ ^ 2 < -Real.log (c n) := (le_max_right _ _).trans_lt hC
    simpa only [mul_comm (-Real.log (c n))] using (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hRat
  have hSquare : (m n) ^ 2 < δ ^ 2 :=
    lt_of_mul_lt_mul_right (hUpper.trans_lt hBelow) hSign.le
  rw [Real.dist_eq, sub_zero]
  by_contra! h
  exact (not_le_of_gt hSquare) (by simpa only [sq_abs] using pow_le_pow_left₀ hδ.le h 2)

/-- The Gibbs magnetization of the spin-half square torus vanishes along
every positive field sequence tending to zero as its side grows. -/
theorem mw_square_spin_half_joint_zero_field (β : ℝ) (hβ : 0 < β)
    (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) (hbPos : ∀ᶠ n in atTop, 0 < b n)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n, MWSquareSpinHalf (n + 1) β (b n) (ιN n)) :
    Tendsto (fun n => mwSquareMagnetization (S n)) atTop (𝓝 0) := by
  let q (n : ℕ) := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  have hq : Tendsto q atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
  refine mw_square_joint_limit_of_budget q b _ (β * Real.pi ^ 2) hq hb ?_
  filter_upwards [hbPos] with n hbn
  have hDen : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hCut : 1 ≤ q n * ((n + 1 : ℕ) : ℝ) := by
    dsimp only [q]
    rw [div_mul_cancel₀ _ hDen.ne']
    linarith [Real.pi_gt_three]
  exact ⟨div_pos (by positivity) hDen, hbn, hCut,
    mw_square_spin_half_finite (S n) hβ hbn n (Nat.lt_succ_self n)⟩

end Coelestis.CriticalPhenomena
