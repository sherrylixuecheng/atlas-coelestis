import Coelestis.CriticalPhenomena.MerminWagnerLineFixedField
import Coelestis.CriticalPhenomena.MerminWagnerSpinHalfRing

/-!
# CP-131 · Joint vanishing-field and volume limit on the spin-half Heisenberg ring

At fixed positive inverse temperature, use the finite Gibbs magnetization
budget for the periodic nearest-neighbor ferromagnet with unit exchange.
For mesh width `q = 2π/L` and positive field `b ≤ 1`, replace the mass in
the infrared sum by `max (√b) (2q)` squared. The sum only decreases, and
the line mesh bound applies at the larger mass. This gives joint convergence
on the product of the large-ring and positive vanishing-field filters.
The scope is the spin-half ring. General spin and existence of fixed-field
thermodynamic limits remain separate questions. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Filter
open scoped BigOperators Topology

namespace Coelestis.CriticalPhenomena

/-- The finite ring bound is uniform across the field and mesh scales. -/
theorem mw_ring_spin_half_joint_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} {β b : ℝ} (S : MWRingSpinHalf (n + 1) β b ι)
    (hβ : 0 < β) (hb : 0 < b) (hbOne : b ≤ 1) (hn : 2 ≤ n) :
    let q := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    (mwRingMagnetization S) ^ 2 ≤ 2 * β * Real.pi * max (Real.sqrt b) (2 * q) := by
  let q : ℝ := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  let s := max (Real.sqrt b) (2 * q)
  have hDen : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hq : 0 < q := div_pos (by positivity) hDen
  have hs : 0 < s := (Real.sqrt_pos.2 hb).trans_le (le_max_left _ _)
  have hMass : b ≤ s ^ 2 := by
    rw [← Real.sq_sqrt hb.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
  have hnReal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hCut : 1 ≤ q * n := by
    dsimp [q]
    rw [div_mul_eq_mul_div₀]
    apply (le_div_iff₀ hDen).mpr
    push_cast
    nlinarith [mul_nonneg (show 0 ≤ 2 * Real.pi - 2 by linarith [Real.pi_gt_three])
      (show 0 ≤ (n : ℝ) - 1 by linarith)]
  have hsCut : s ≤ q * n := max_le
    ((Real.sqrt_le_one.2 hbOne).trans hCut) (by
      simpa only [mul_comm (2 : ℝ) q] using mul_le_mul_of_nonneg_left hnReal hq.le)
  have hCompare : merminWagnerLineResolvent n q (s ^ 2) ≤ merminWagnerLineResolvent n q b := by
    unfold merminWagnerLineResolvent
    apply mul_le_mul_of_nonneg_left _ hq.le
    apply Finset.sum_le_sum
    intro j _
    exact inv_anti₀ (by linarith only [hb, Real.cos_le_one (q * j)]) (add_le_add_left hMass _)
  have hBudget : (mwRingMagnetization S) ^ 2 * merminWagnerLineResolvent n q (s ^ 2) ≤
      β * Real.pi / 2 :=
    (mul_le_mul_of_nonneg_left hCompare (sq_nonneg _)).trans
      (mw_ring_spin_half_finite S hβ hb n (Nat.lt_succ_self n))
  have hFine : q ≤ Real.sqrt (s ^ 2) / 2 := by
    rw [Real.sqrt_sq hs.le]
    linarith only [show 2 * q ≤ s from le_max_right _ _]
  have hBound := merminWagner_line_fixed_field_order n q (s ^ 2) (mwRingMagnetization S)
    (β * Real.pi / 2) hq (sq_pos_of_pos hs) hFine (by rwa [Real.sqrt_sq hs.le]) hBudget
  calc
    _ ≤ 4 * (β * Real.pi / 2) * Real.sqrt (s ^ 2) := hBound
    _ = _ := by rw [Real.sqrt_sq hs.le]; ring

/-- The Gibbs magnetization vanishes as the ring grows and the positive field vanishes
jointly, with no restriction on the relative rates. -/
theorem mw_ring_spin_half_joint_zero_field (β : ℝ) (hβ : 0 < β)
    (ιN : ℕ → Type*) [∀ n, Fintype (ιN n)] [∀ n, DecidableEq (ιN n)]
    (S : ∀ n (b : ℝ), MWRingSpinHalf (n + 1) β b (ιN n)) :
    Tendsto (fun nb : ℕ × ℝ => mwRingMagnetization (S nb.1 nb.2))
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let F : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝[>] (0 : ℝ)
  let q (n : ℕ) : ℝ := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
  have hSize : Tendsto (fun nb : ℕ × ℝ => nb.1) F atTop := tendsto_fst
  have hField : Tendsto (fun nb : ℕ × ℝ => nb.2) F (𝓝[>] (0 : ℝ)) := tendsto_snd
  have hq : Tendsto q atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
  have hSqrt : Tendsto (fun nb : ℕ × ℝ => Real.sqrt nb.2) F (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp (hField.mono_right nhdsWithin_le_nhds)
  have hScale : Tendsto (fun nb : ℕ × ℝ => max (Real.sqrt nb.2) (2 * q nb.1)) F (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero, max_self] using
      hSqrt.max ((hq.comp hSize).const_mul (2 : ℝ))
  have hWeighted : Tendsto (fun nb : ℕ × ℝ => 2 * β * Real.pi *
      max (Real.sqrt nb.2) (2 * q nb.1)) F (𝓝 0) := by
    simpa only [mul_zero] using hScale.const_mul (2 * β * Real.pi)
  have hBound : Tendsto (fun nb : ℕ × ℝ => Real.sqrt (2 * β * Real.pi *
      max (Real.sqrt nb.2) (2 * q nb.1))) F (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hWeighted
  refine squeeze_zero_norm' ?_ hBound
  filter_upwards [hSize.eventually (eventually_ge_atTop (2 : ℕ)),
    hField.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))] with nb hn hb
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (mw_ring_spin_half_joint_bound (S nb.1 nb.2) hβ hb.1 hb.2.le hn)

end Coelestis.CriticalPhenomena
