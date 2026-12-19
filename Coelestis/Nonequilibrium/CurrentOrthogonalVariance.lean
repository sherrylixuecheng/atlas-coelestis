import Mathlib

/-!
# NE-16 · Stationary orthogonal-increment variance rate

The sum of centered pairwise orthogonal increments in a real L²
space has variance equal to the sum of their variances. With
a common increment variance this is exactly linear in time.
Adding a uniformly L²-bounded corrector preserves the rate.
This is the Hilbert-space step after a martingale decomposition;
construction of the jump-process increments remains separate.

## NE-16 · A bounded boundary corrector leaves the variance rate unchanged

Represent centered square-integrable random variables by their L²
vectors. At time n, a current differs from its centered martingale by
a boundary corrector of uniformly bounded L² norm. The reverse triangle
inequality bounds the difference of their scaled standard deviations
by C/√n, which vanishes. Squaring proves equality of long-time variance
rates. Identifying the corrected current as a martingale and computing
its predictable bracket for a specific jump process are separate.
-/

set_option autoImplicit false
open Filter
open scoped BigOperators Topology RealInnerProductSpace InnerProductSpace

namespace Coelestis.Nonequilibrium

theorem current_variance_boundary_limit {E : Type*} [NormedAddCommGroup E]
    (M R : ℕ → E) (C σ : ℝ) (hC : ∀ n, ‖R n‖ ≤ C)
    (hM : Tendsto (fun n => ‖M n‖ / Real.sqrt (n : ℝ)) atTop (𝓝 σ)) :
    Tendsto (fun n => ‖M n + R n‖ ^ 2 / (n : ℝ)) atTop (𝓝 (σ ^ 2)) := by
  have hscale : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hcor : Tendsto (fun n : ℕ => C / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    by simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
      ((tendsto_inv_atTop_zero.comp hscale).const_mul C)
  let d (n : ℕ) := ‖M n + R n‖ / Real.sqrt (n : ℝ) - ‖M n‖ / Real.sqrt (n : ℝ)
  have hd : Tendsto d atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hcor
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have hr : |‖M n + R n‖ - ‖M n‖| ≤ ‖R n‖ := by
      simpa using abs_norm_sub_norm_le (M n + R n) (M n)
    dsimp only [d]
    rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right (hr.trans (hC n)) hp.le
  have hJ : Tendsto (fun n => ‖M n + R n‖ / Real.sqrt (n : ℝ)) atTop (𝓝 σ) := by
    convert hd.add hM using 1
    · ext n
      dsimp [d]
      ring
    · simp
  convert hJ.pow 2 using 1
  ext n
  rw [div_pow, Real.sq_sqrt (by positivity)]

theorem current_orthogonal_variance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : ℕ → E) (v : ℝ) (ho : ∀ i j : ℕ, i < j → ⟪D i, D j⟫_ℝ = 0)
    (hv : ∀ j, ‖D j‖ ^ 2 = v) (n : ℕ) :
    ‖∑ j ∈ Finset.range n, D j‖ ^ 2 = (n : ℝ) * v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, norm_add_sq_real, sum_inner, ih, hv]
    have h : (∑ i ∈ Finset.range n, ⟪D i, D n⟫_ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi => ho i n (Finset.mem_range.mp hi)
    rw [h]
    push_cast
    ring

theorem current_corrected_orthogonal_variance_rate {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D R : ℕ → E) (v C : ℝ) (ho : ∀ i j : ℕ, i < j → ⟪D i, D j⟫_ℝ = 0)
    (hv : ∀ j, ‖D j‖ ^ 2 = v) (hC : ∀ n, ‖R n‖ ≤ C) :
    Tendsto (fun n : ℕ => ‖(∑ j ∈ Finset.range n, D j) + R n‖ ^ 2 / (n : ℝ))
      atTop (𝓝 v) := by
  have hv₀ : 0 ≤ v := hv 0 ▸ sq_nonneg _
  have hlim : Tendsto (fun n : ℕ => ‖∑ j ∈ Finset.range n, D j‖ / Real.sqrt (n : ℝ))
      atTop (𝓝 (Real.sqrt v)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hp : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have h := current_orthogonal_variance D v ho hv n
    have hs := congrArg Real.sqrt h
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg n)] at hs
    rw [hs, mul_comm, mul_div_cancel_right₀ _ hp.ne']
  have h := current_variance_boundary_limit (fun n => ∑ j ∈ Finset.range n, D j)
    R C (Real.sqrt v) hC hlim
  simpa [Real.sq_sqrt hv₀] using h

end Coelestis.Nonequilibrium
