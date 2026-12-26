import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

/-!
# Discrete Einstein-Green-Kubo limit as a Cesaro sum (NE-11, NE-31)

Theory: for sampled stationary velocities the mean-square displacement is a triangular sum
of the velocity autocorrelation, and its long-time slope is the diffusivity.
Setting: velocities are vectors in a real inner product space (for example square-integrable
random vectors), so the ensemble average of a product is the inner product.
Proved: stationarity implies the triangular identity; under that identity the Einstein limit
exists exactly when the partial sums of the autocorrelation converge in the Cesaro sense;
ordinary convergence of the partial sums is enough; two counterexamples to dropping
absolute summability in NE-31.1.
Proof sketch: exchange the order of the triangular double sum, then use the Cesaro mean.
Not covered: convergence of estimators from finite trajectories, continuous time.
Catalogue ids: NE-11, NE-31. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Nonequilibrium

open Filter Finset
open scoped Topology RealInnerProductSpace

/-- Sum of the autocorrelation over the positive lags `1, ..., j`. -/
def lagPartialSum (C : ℕ → ℝ) (j : ℕ) : ℝ := ∑ k ∈ Ico 1 (j + 1), C k

/-- The triangular sum is the sum of the first `n` lag partial sums. -/
theorem triangular_sum_eq_partialSums (C : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k = ∑ j ∈ range n, lagPartialSum C j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hSplit : ∑ k ∈ Ico 1 (n + 1), (((n + 1 : ℕ) : ℝ) - k) * C k =
        ∑ k ∈ Ico 1 (n + 1), ((n : ℝ) - k) * C k + ∑ k ∈ Ico 1 (n + 1), C k := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      push_cast
      ring
    have hLast : ∑ k ∈ Ico 1 (n + 1), ((n : ℝ) - k) * C k =
        ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        simp
      · rw [sum_Ico_succ_top hn, sub_self, zero_mul, add_zero]
    rw [hSplit, hLast, sum_range_succ, ih, lagPartialSum]

/-- Stationary second moments give the triangular mean-square displacement identity. -/
theorem stationary_displacement_msd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H) (C : ℕ → ℝ) (dt : ℝ)
    (hStationary : ∀ i k : ℕ, ⟪v i, v (i + k)⟫ = C k) (n : ℕ) :
    ‖dt • ∑ i ∈ range n, v i‖ ^ 2 =
      dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k) := by
  have hCross (n : ℕ) : ⟪∑ i ∈ range n, v i, v n⟫ = lagPartialSum C n := by
    have hTerm : ∀ i ∈ range n, ⟪v i, v n⟫ = C (n - 1 - i + 1) := by
      intro i hi
      have hlt : i < n := mem_range.mp hi
      have hIndex : i + (n - 1 - i + 1) = n := by omega
      have h := hStationary i (n - 1 - i + 1)
      rwa [hIndex] at h
    rw [sum_inner, sum_congr rfl hTerm, sum_range_reflect (fun j => C (j + 1)) n,
      lagPartialSum, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact sum_congr rfl fun j _ => by rw [add_comm]
  have hNorm (n : ℕ) : ‖∑ i ∈ range n, v i‖ ^ 2 =
      (n : ℝ) * C 0 + 2 * ∑ j ∈ range n, lagPartialSum C j := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hSelf : ‖v n‖ ^ 2 = C 0 := by
        rw [← real_inner_self_eq_norm_sq]
        exact hStationary n 0
      rw [sum_range_succ, norm_add_sq_real, ih, hCross, hSelf,
        sum_range_succ (fun j => lagPartialSum C j)]
      push_cast
      ring
  rw [norm_smul, mul_pow, hNorm, triangular_sum_eq_partialSums, Real.norm_eq_abs, sq_abs]

/-- The Einstein limit exists with a given value exactly when the lag partial sums have the
corresponding Cesaro limit. No summability is assumed. -/
theorem green_kubo_limit_iff_cesaro (MSD C : ℕ → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (hIdentity : ∀ n : ℕ,
      MSD n = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) (s : ℝ) :
    Tendsto (fun n : ℕ => MSD n / (6 * dt * n)) atTop (𝓝 (dt / 6 * (C 0 + 2 * s))) ↔
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, lagPartialSum C j) atTop (𝓝 s) := by
  have hEq : ∀ᶠ n : ℕ in atTop, MSD n / (6 * dt * n) =
      dt / 6 * (C 0 + 2 * ((n : ℝ)⁻¹ * ∑ j ∈ range n, lagPartialSum C j)) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hInv : (n : ℝ)⁻¹ * n = 1 := inv_mul_cancel₀ hn'
    have hDen : 6 * dt * (n : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hdt.ne') hn'
    rw [hIdentity n, triangular_sum_eq_partialSums, div_eq_iff hDen]
    linear_combination (-2 * dt ^ 2 * ∑ j ∈ range n, lagPartialSum C j) * hInv
  constructor
  · intro h
    have hBack := ((h.const_mul (6 / dt)).sub_const (C 0)).div_const 2
    have hValue : (6 / dt * (dt / 6 * (C 0 + 2 * s)) - C 0) / 2 = s := by
      field_simp
      ring
    rw [hValue] at hBack
    refine hBack.congr' ?_
    filter_upwards [hEq] with n hn
    rw [hn]
    field_simp
    ring
  · intro h
    refine (((h.const_mul 2).const_add (C 0)).const_mul (dt / 6)).congr' ?_
    filter_upwards [hEq] with n hn
    exact hn.symm

/-- Convergence of the lag partial sums, possibly conditional, gives the Einstein limit. -/
theorem green_kubo_limit_of_convergent (MSD C : ℕ → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (hIdentity : ∀ n : ℕ,
      MSD n = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) {s : ℝ}
    (hPartial : Tendsto (lagPartialSum C) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => MSD n / (6 * dt * n)) atTop (𝓝 (dt / 6 * (C 0 + 2 * s))) :=
  (green_kubo_limit_iff_cesaro MSD C hdt hIdentity s).mpr hPartial.cesaro

/-- Constant autocorrelation (ballistic motion): the triangular identity holds and the
Einstein ratio has no finite limit. -/
theorem green_kubo_constant_counterexample :
    ∃ MSD C : ℕ → ℝ,
      (∀ n : ℕ, MSD n =
        (1 : ℝ) ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) ∧
      ¬ Summable (fun k => ‖C k‖) ∧
      ∀ D : ℝ, ¬ Tendsto (fun n : ℕ => MSD n / (6 * 1 * n)) atTop (𝓝 D) := by
  refine ⟨fun n => (n : ℝ) ^ 2, fun _ => 1, ?_, ?_, ?_⟩
  · intro n
    have hPartial (j : ℕ) : lagPartialSum (fun _ => (1 : ℝ)) j = j := by
      simp [lagPartialSum]
    have hGauss (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = (n : ℝ) ^ 2 - n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, mul_add, ih]
        push_cast
        ring
    rw [triangular_sum_eq_partialSums]
    simp only [hPartial]
    rw [hGauss]
    ring
  · intro h
    have hZero := h.tendsto_atTop_zero
    simp only [norm_one] at hZero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hZero)
  · intro D
    have hGrow : Tendsto (fun n : ℕ => (n : ℝ) * (1 / 6)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num)
    have hSame : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / (6 * 1 * n)) atTop atTop := by
      refine hGrow.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp
    exact not_tendsto_nhds_of_tendsto_atTop hSame D

/-- Alternating autocorrelation: the Einstein ratio converges to zero, while the formula of
NE-31.1 read with the unconditional sum (zero for a nonsummable family) gives `1/6`. -/
theorem green_kubo_alternating_counterexample :
    ∃ MSD C : ℕ → ℝ,
      (∀ n : ℕ, MSD n =
        (1 : ℝ) ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) ∧
      Tendsto (fun n : ℕ => MSD n / (6 * 1 * n)) atTop (𝓝 0) ∧
      (1 : ℝ) / 6 * (C 0 + 2 * ∑' k, if 1 ≤ k then C k else 0) = 1 / 6 := by
  let C : ℕ → ℝ := fun k => (-1) ^ k
  have hPartial (j : ℕ) : lagPartialSum C j = ((-1) ^ j - 1) / 2 := by
    induction j with
    | zero => simp [lagPartialSum]
    | succ j ih =>
      have hStep : lagPartialSum C (j + 1) = lagPartialSum C j + C (j + 1) := by
        unfold lagPartialSum
        exact sum_Ico_succ_top (by omega) C
      rw [hStep, ih]
      simp only [C, pow_succ]
      ring
  have hSum (n : ℕ) : (n : ℝ) * C 0 + 2 * ∑ j ∈ range n, lagPartialSum C j =
      (1 - (-1) ^ n) / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, hPartial]
      have hC : C 0 = 1 := by simp [C]
      rw [hC] at ih ⊢
      push_cast
      rw [pow_succ]
      linear_combination ih
  refine ⟨fun n => (1 - (-1) ^ n) / 2, C, ?_, ?_, ?_⟩
  · intro n
    rw [triangular_sum_eq_partialSums, hSum]
    ring
  · have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hRange (n : ℕ) : 0 ≤ (1 - (-1 : ℝ) ^ n) / 2 ∧ (1 - (-1 : ℝ) ^ n) / 2 ≤ 1 := by
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num
    refine squeeze_zero (fun n => ?_) (fun n => ?_) hInv
    · exact div_nonneg (hRange n).1 (by positivity)
    · have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
      calc
        (1 - (-1 : ℝ) ^ n) / 2 / (6 * 1 * n) = (1 - (-1 : ℝ) ^ n) / 2 * (1 / 6) * (n : ℝ)⁻¹ := by
          rw [div_eq_mul_inv _ (6 * 1 * (n : ℝ)), mul_inv]
          ring
        _ ≤ 1 * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith [(hRange n).1, (hRange n).2]) hn
        _ = (n : ℝ)⁻¹ := one_mul _
  · have hNot : ¬ Summable (fun k : ℕ => if 1 ≤ k then C k else 0) := by
      intro h
      have hZero := h.tendsto_atTop_zero.norm
      have hOne : Tendsto (fun k : ℕ => ‖if 1 ≤ k then C k else 0‖) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with k hk
        simp [C, hk]
      rw [norm_zero] at hZero
      exact one_ne_zero (tendsto_nhds_unique hOne hZero)
    rw [tsum_eq_zero_of_not_summable hNot]
    simp [C]

end Coelestis.Nonequilibrium
