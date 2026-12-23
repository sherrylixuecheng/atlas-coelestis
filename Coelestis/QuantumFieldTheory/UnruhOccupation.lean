import Mathlib

/-!
# QF-140 · Normalization and Planck occupation of a Rindler mode (part of QF-24)

Assume the single-mode Bogoliubov amplitude relation
|β| = exp(−πωc/a)|α| and canonical norm difference one. The pair probability
ratio is the square of the amplitude ratio. The normalized geometric law
then has mean |β|² for a mode with positive dimensionless energy. Shifting the
number weights by one gives the same scalar recurrence for the mean as the
Bogoliubov normalization gives for |β|². The amplitude relation is a hypothesis.
-/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- The scalar recurrence shared by the geometric mean and the mode occupation. -/
private theorem planck_of_recurrence {x m : ℝ} (hx : 0 < x)
    (h : m = Real.exp (-x) * (m + 1)) : m = 1 / (Real.exp x - 1) := by
  rw [Real.exp_neg, inv_mul_eq_div, eq_div_iff (Real.exp_pos x).ne'] at h
  apply (eq_div_iff (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne').2
  rw [mul_sub, mul_one, h, add_sub_cancel_left]

/-- Geometric Rindler number weights, including the vacuum. -/
theorem rindler_number_law (x : ℝ) (hx : 0 < x) :
    let q := Real.exp (-x)
    HasSum (fun n : ℕ => (1 - q) * q ^ n) 1 ∧
    HasSum (fun n : ℕ => (n : ℝ) * ((1 - q) * q ^ n)) (1 / (Real.exp x - 1)) := by
  let q := Real.exp (-x)
  let weight (n : ℕ) := (1 - q) * q ^ n
  let moment (n : ℕ) := (n : ℝ) * weight n
  have hq : 0 < q := Real.exp_pos _
  have hqLt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hqNorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hq]
  have hWeight : HasSum weight 1 := by
    simpa [weight, sub_ne_zero.mpr hqLt.ne'] using
      (hasSum_geometric_of_lt_one hq.le hqLt).mul_left (1 - q)
  have hSummable : Summable moment := by
    simpa [moment, weight, mul_left_comm, pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hqNorm).mul_left (1 - q)
  let m := ∑' n, moment n
  have hMoment : HasSum moment m := hSummable.hasSum
  -- Shifting the number by one multiplies the weight by q and adds one to the number.
  have hTail : HasSum (fun n => moment (n + 1)) m := by
    simpa [moment] using (hasSum_nat_add_iff' 1).2 hMoment
  have hShifted : HasSum (fun n => moment (n + 1)) (q * (m + 1)) := by
    convert (hMoment.add hWeight).mul_left q using 1
    funext n
    simp only [moment, weight, Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  have hPlanck := planck_of_recurrence hx (hTail.unique hShifted)
  exact ⟨hWeight, hPlanck ▸ hMoment⟩

/-- Here x = 2πωc/a, the dimensionless energy at the Unruh temperature. -/
theorem unruh_bogoliubov_planck (α β : ℂ) (x : ℝ) (hx : 0 < x)
    (hn : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1) (hr : ‖β‖ = Real.exp (-x / 2) * ‖α‖) :
    ‖β‖ ^ 2 = 1 / (Real.exp x - 1) ∧
      HasSum (fun n : ℕ => (n : ℝ) * ((1 - Real.exp (-x)) * Real.exp (-x) ^ n)) (‖β‖ ^ 2) := by
  have hExp : Real.exp (-x / 2) ^ 2 = Real.exp (-x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hSquare : ‖β‖ ^ 2 = Real.exp (-x) * ‖α‖ ^ 2 := by
    rw [hr, mul_pow, hExp]
  have hNormalize : ‖α‖ ^ 2 = ‖β‖ ^ 2 + 1 := by linarith only [hn]
  have hPlanck := planck_of_recurrence hx (hSquare.trans (congrArg _ hNormalize))
  exact ⟨hPlanck, by rw [hPlanck]; exact (rindler_number_law x hx).2⟩

theorem unruh_mode_overlap_planck
    (α β : ℂ) (x : ℝ) (hx : 0 < x)
    (hn : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1)
    (hr : ‖β‖ = Real.exp (-x / 2) * ‖α‖) :
    ‖β‖ ^ 2 = 1 / (Real.exp x - 1) :=
  (unruh_bogoliubov_planck α β x hx hn hr).1

end Coelestis.QuantumFieldTheory
