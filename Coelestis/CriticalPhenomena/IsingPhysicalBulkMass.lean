import Coelestis.CriticalPhenomena.IsingPhysicalLeakage

/-!
CP-06. Mean squared column norm of the physical Toeplitz sections.
Each Fourier lag m occurs (N - |m|)₊ times. Parseval and dominated
convergence then give vanishing mean leakage. This trace limit alone
does not control the logarithm of the determinant.
-/

set_option autoImplicit false
open AddCircle Finset Filter
open scoped Topology
namespace Coelestis.CriticalPhenomena

local instance instFactZeroLtOnePhysicalBulkMass : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

local notation "unitPeriodFourierCoeff" =>
  @AddCircle.fourierCoeff (1 : ℝ) (Fact.mk zero_lt_one) ℂ inferInstance inferInstance

theorem ising_lag_sum (b : ℤ → ℝ) (N : ℕ) :
    (∑ j ∈ Ico (0 : ℤ) N, ∑ i ∈ Ico (0 : ℤ) N, b (i-j)) =
      ∑' m : ℤ, ((N - m.natAbs : ℕ) : ℝ) * b m := by
  let indices := Ico (0 : ℤ) N
  let lags := Icc (-(N : ℤ)) N
  have count (m : ℤ) : ((indices.filter fun j => m+j ∈ indices).card : ℝ) =
      ((N - m.natAbs : ℕ) : ℝ) := by
    congr 1
    by_cases hm : 0 ≤ m
    · have eq : (indices.filter fun j => m+j ∈ indices) = Ico 0 ((N : ℤ)-m) := by
        ext j
        simp only [indices, mem_filter, mem_Ico]
        omega
      rw [eq, Int.card_Ico]
      omega
    · have eq : (indices.filter fun j => m+j ∈ indices) = Ico (-m) (N : ℤ) := by
        ext j
        simp only [indices, mem_filter, mem_Ico]
        omega
      rw [eq, Int.card_Ico]
      omega
  have row (j : ℤ) (hj : j ∈ indices) :
      (∑ i ∈ indices, b (i-j)) = ∑ m ∈ lags, if m+j ∈ indices then b m else 0 := by
    have image_eq : indices.image (fun i => i-j) = lags.filter (fun m => m+j ∈ indices) := by
      ext m
      simp only [mem_image, mem_filter, lags, mem_Icc, indices, mem_Ico] at hj ⊢
      constructor
      · rintro ⟨i, hi, rfl⟩
        omega
      · intro hm
        exact ⟨m+j, hm.2, by omega⟩
    rw [← sum_filter, ← image_eq, sum_image]
    intro i _ i' _ hh
    change i - j = i' - j at hh
    omega
  calc
    _ = ∑ j ∈ indices, ∑ m ∈ lags, if m+j ∈ indices then b m else 0 :=
      sum_congr rfl row
    _ = ∑ m ∈ lags, ∑ j ∈ indices, if m+j ∈ indices then b m else 0 := sum_comm
    _ = ∑ m ∈ lags, ((N - m.natAbs : ℕ) : ℝ) * b m := by
      refine sum_congr rfl fun m _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, count]
    _ = _ := by
      symm
      apply tsum_eq_sum
      intro m hm
      have ze : N - m.natAbs = 0 := by
        simp only [lags, mem_Icc] at hm
        omega
      simp [ze]

theorem ising_physical_bulk_mass {k : ℝ} (hk : |k| < 1) :
    Tendsto (fun N : ℕ =>
      (∑ j ∈ Ico (0 : ℤ) N, ∑ i ∈ Ico (0 : ℤ) N,
        ‖unitPeriodFourierCoeff (isingPhysicalSymbol k) (i-j)‖ ^ 2) / N) atTop (𝓝 1) := by
  let b (m : ℤ) := ‖AddCircle.fourierCoeff (isingPhysicalSymbol k) m‖ ^ 2
  let weight (N : ℕ) (m : ℤ) := ((N - m.natAbs : ℕ) : ℝ) / N
  have bsum : HasSum b 1 := ising_physical_parseval hk
  have reciprocals : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have weight_limit (m : ℤ) : Tendsto (fun N => weight N m) atTop (𝓝 1) := by
    have h : Tendsto (fun N : ℕ => 1 - (m.natAbs : ℝ) * (N : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (reciprocals.const_mul (m.natAbs : ℝ)).const_sub 1
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop m.natAbs] with N hN
    have nz : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)).ne'
    dsimp [weight]
    rw [Nat.cast_sub hN.le, sub_div, div_self nz, div_eq_mul_inv]
  have converge (m : ℤ) : Tendsto (fun N => weight N m * b m) atTop (𝓝 (b m)) := by
    simpa only [one_mul] using (weight_limit m).mul_const (b m)
  have bound (N : ℕ) (m : ℤ) : ‖weight N m * b m‖ ≤ b m := by
    have hn : 0 ≤ weight N m := by unfold weight; positivity
    have hb : 0 ≤ b m := sq_nonneg _
    have hone : weight N m ≤ 1 := by
      unfold weight
      by_cases hN : N = 0
      · simp [hN]
      · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).mpr
          (Nat.cast_le.mpr (Nat.sub_le _ _))
    rw [Real.norm_of_nonneg (mul_nonneg hn hb)]
    exact mul_le_of_le_one_left hb hone
  have h := tendsto_tsum_of_dominated_convergence bsum.summable converge
    (Filter.Eventually.of_forall bound)
  rw [bsum.tsum_eq] at h
  apply h.congr'
  filter_upwards with N
  change (∑' m, weight N m * b m) =
    (∑ j ∈ Ico (0 : ℤ) N, ∑ i ∈ Ico (0 : ℤ) N, b (i-j)) / N
  rw [ising_lag_sum, ← tsum_div_const]
  congr with m
  dsimp [weight]
  ring

end Coelestis.CriticalPhenomena
