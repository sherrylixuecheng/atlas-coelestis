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
Catalogue ids: NE-11, NE-31. Proof by GPT-6.2 Sol medium.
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
    rw [Finset.sum_range_succ, ← ih]
    cases n with
    | zero => simp [lagPartialSum]
    | succ n =>
      let k := n + 1
      have hk : 1 ≤ k := by omega
      change (∑ j ∈ Ico 1 (k + 1), ((k + 1 : ℕ) - (j : ℝ)) * C j) =
        (∑ j ∈ Ico 1 k, ((k : ℝ) - j) * C j) + lagPartialSum C k
      unfold lagPartialSum
      rw [Finset.sum_Ico_succ_top hk, Finset.sum_Ico_succ_top hk]
      have hSplit :
          (∑ j ∈ Ico 1 k, (((k + 1 : ℕ) : ℝ) - j) * C j) =
            ∑ j ∈ Ico 1 k, (((k : ℝ) - j) * C j + C j) := by
        apply Finset.sum_congr rfl
        intro j _
        push_cast
        ring
      rw [hSplit, Finset.sum_add_distrib]
      push_cast
      ring

/-- Stationary second moments give the triangular mean-square displacement identity. -/
theorem stationary_displacement_msd {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H) (C : ℕ → ℝ) (dt : ℝ)
    (hStationary : ∀ i k : ℕ, ⟪v i, v (i + k)⟫ = C k) (n : ℕ) :
    ‖dt • ∑ i ∈ range n, v i‖ ^ 2 =
      dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k) := by
  have hPair (k : ℕ) :
      ⟪∑ i ∈ range k, v i, v k⟫ = lagPartialSum C k := by
    rw [sum_inner]
    unfold lagPartialSum
    refine Finset.sum_bij (fun i _ => k - i) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_range.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i hi j hj hEq
      have hi' := Finset.mem_range.mp hi
      have hj' := Finset.mem_range.mp hj
      omega
    · intro j hj
      have hj' := Finset.mem_Ico.mp hj
      exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [← hStationary i (k - i), Nat.add_sub_of_le hi'.le]
  have hNorm (k : ℕ) : ‖v k‖ ^ 2 = C 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa using hStationary k 0
  have hSum (k : ℕ) : ‖∑ i ∈ range k, v i‖ ^ 2 =
      (k : ℝ) * C 0 + 2 * ∑ j ∈ range k, lagPartialSum C j := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [Finset.sum_range_succ (f := v), norm_add_sq_real, hNorm, hPair, hk,
        Finset.sum_range_succ]
      push_cast
      ring
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hSum, triangular_sum_eq_partialSums]

/-- The Einstein limit exists with a given value exactly when the lag partial sums have the
corresponding Cesaro limit. No summability is assumed. -/
theorem green_kubo_limit_iff_cesaro (MSD C : ℕ → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (hIdentity : ∀ n : ℕ,
      MSD n = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) (s : ℝ) :
    Tendsto (fun n : ℕ => MSD n / (6 * dt * n)) atTop (𝓝 (dt / 6 * (C 0 + 2 * s))) ↔
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ j ∈ range n, lagPartialSum C j) atTop (𝓝 s) := by
  let F (n : ℕ) := MSD n / (6 * dt * n)
  let A (n : ℕ) := (n : ℝ)⁻¹ * ∑ j ∈ range n, lagPartialSum C j
  have hAffine : F =ᶠ[atTop] fun n => dt / 6 * (C 0 + 2 * A n) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    change MSD n / (6 * dt * n) = _
    rw [hIdentity, triangular_sum_eq_partialSums]
    dsimp [A]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    field_simp [hdt.ne', hn'] <;> ring
  constructor
  · intro h
    have hg := h.congr' hAffine
    have hc : Tendsto (fun _ : ℕ => C 0) atTop (𝓝 (C 0)) := tendsto_const_nhds
    have hscaled := ((hg.const_mul (6 / dt)).sub hc).div_const 2
    change Tendsto (fun n => (6 / dt * (dt / 6 * (C 0 + 2 * A n)) - C 0) / 2) atTop
      (𝓝 ((6 / dt * (dt / 6 * (C 0 + 2 * s)) - C 0) / 2)) at hscaled
    have hCancel (x : ℝ) : (6 / dt * (dt / 6 * (C 0 + 2 * x)) - C 0) / 2 = x := by
      field_simp [hdt.ne'] <;> ring
    simpa only [hCancel] using hscaled
  · intro h
    have hscaled := ((h.const_mul 2).const_add (C 0)).const_mul (dt / 6)
    exact hscaled.congr' hAffine.symm

/-- Convergence of the lag partial sums, possibly conditional, gives the Einstein limit. -/
theorem green_kubo_limit_of_convergent (MSD C : ℕ → ℝ) {dt : ℝ} (hdt : 0 < dt)
    (hIdentity : ∀ n : ℕ,
      MSD n = dt ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) {s : ℝ}
    (hPartial : Tendsto (lagPartialSum C) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => MSD n / (6 * dt * n)) atTop (𝓝 (dt / 6 * (C 0 + 2 * s))) := by
  exact (green_kubo_limit_iff_cesaro MSD C hdt hIdentity s).mpr hPartial.cesaro

/-- Constant autocorrelation (ballistic motion): the triangular identity holds and the
Einstein ratio has no finite limit. -/
theorem green_kubo_constant_counterexample :
    ∃ MSD C : ℕ → ℝ,
      (∀ n : ℕ, MSD n =
        (1 : ℝ) ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) ∧
      ¬ Summable (fun k => ‖C k‖) ∧
      ∀ D : ℝ, ¬ Tendsto (fun n : ℕ => MSD n / (6 * 1 * n)) atTop (𝓝 D) := by
  let C : ℕ → ℝ := fun _ => 1
  let MSD (n : ℕ) := (n : ℝ) ^ 2
  have hStationary (i k : ℕ) : ⟪(1 : ℝ), (1 : ℝ)⟫ = C k := by simp [C]
  refine ⟨MSD, C, ?_, ?_, ?_⟩
  · intro n
    simpa [MSD, nsmul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) from Nat.cast_nonneg n)] using
      stationary_displacement_msd (fun _ => (1 : ℝ)) C 1 hStationary n
  · intro h
    have hZero := h.tendsto_atTop_zero
    simp only [C, norm_one] at hZero
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hZero)
  · intro D hD
    have hEq : (fun n : ℕ => MSD n / (6 * 1 * n)) = fun n : ℕ => (n : ℝ) / 6 := by
      funext n
      by_cases hn : n = 0
      · simp [hn, MSD]
      · have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn
        dsimp [MSD]
        field_simp [hne] <;> ring
    rw [hEq] at hD
    have hPos : 0 < (6 : ℝ)⁻¹ := by norm_num
    have hTop := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_mul_atTop hPos
    exact not_tendsto_atTop_of_tendsto_nhds hD (by simpa [div_eq_mul_inv, mul_comm] using hTop)

/-- Alternating autocorrelation: the Einstein ratio converges to zero, while the formula of
NE-31.1 read with the unconditional sum (zero for a nonsummable family) gives `1/6`. -/
theorem green_kubo_alternating_counterexample :
    ∃ MSD C : ℕ → ℝ,
      (∀ n : ℕ, MSD n =
        (1 : ℝ) ^ 2 * ((n : ℝ) * C 0 + 2 * ∑ k ∈ Ico 1 n, ((n : ℝ) - k) * C k)) ∧
      Tendsto (fun n : ℕ => MSD n / (6 * 1 * n)) atTop (𝓝 0) ∧
      (1 : ℝ) / 6 * (C 0 + 2 * ∑' k, if 1 ≤ k then C k else 0) = 1 / 6 := by
  let C (k : ℕ) : ℝ := (-1) ^ k
  let MSD (n : ℕ) := (∑ i ∈ range n, C i) ^ 2
  have hStationary (i k : ℕ) : ⟪C i, C (i + k)⟫ = C k := by
    have hs : C i * C i = 1 := by
      dsimp [C]
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have hStep : C (i + k) = C i * C k := by dsimp [C]; rw [pow_add]
    change C (i + k) * C i = C k
    rw [hStep]
    calc
      _ = (C i * C i) * C k := by ring
      _ = C k := by rw [hs, one_mul]
  have hTotal (n : ℕ) : ∑ i ∈ range n, C i = (1 - C n) / 2 := by
    induction n with
    | zero => simp [C]
    | succ n hn =>
      rw [Finset.sum_range_succ, hn]
      dsimp [C]
      rw [pow_succ]
      ring
  have hBound (n : ℕ) : |∑ i ∈ range n, C i| ≤ 1 := by
    rw [hTotal]
    have hAbs : |C n| = 1 := by simp [C, abs_pow]
    have hTwo := abs_le.mp (le_of_eq hAbs)
    exact abs_le.mpr ⟨by linarith [hTwo.2], by linarith [hTwo.1]⟩
  refine ⟨MSD, C, ?_, ?_, ?_⟩
  · intro n
    simpa [MSD, Real.norm_eq_abs, sq_abs] using stationary_displacement_msd C C 1 hStationary n
  · apply squeeze_zero' (g := fun n : ℕ => 1 / (6 * n))
    · exact Eventually.of_forall (fun n => by dsimp [MSD]; positivity)
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn' : 0 < (n : ℝ) := by positivity
      simp only [mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      dsimp [MSD]
      have h := hBound n
      nlinarith only [abs_le.mp h |>.1, abs_le.mp h |>.2,
        mul_nonneg (show 0 ≤ 1 - ∑ i ∈ range n, C i by linarith [abs_le.mp h |>.2])
          (show 0 ≤ 1 + ∑ i ∈ range n, C i by linarith [abs_le.mp h |>.1])]
    · have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv, mul_inv_rev, mul_comm] using hInv.const_mul (6⁻¹ : ℝ)
  · have hNonSum : ¬ Summable (fun k : ℕ => if 1 ≤ k then C k else 0) := by
      intro h
      have hNorm := h.tendsto_atTop_zero.norm
      have hEv : (fun k : ℕ => ‖if 1 ≤ k then C k else 0‖) =ᶠ[atTop] fun _ => 1 := by
        filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
        simp [hk, C, norm_pow]
      have hOne := hNorm.congr' hEv
      have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      exact one_ne_zero (tendsto_nhds_unique hc (by simpa only [norm_zero] using hOne))
    rw [tsum_eq_zero_of_not_summable hNonSum]
    norm_num [C]

end Coelestis.Nonequilibrium
