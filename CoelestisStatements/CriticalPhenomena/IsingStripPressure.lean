import CoelestisStatements.CriticalPhenomena.IsingTorusTransfer
import CoelestisStatements.CriticalPhenomena.OnsagerIsingLimit
import Mathlib

/-!
# CP-05 · From the periodic spin sum to infinite strip pressure

For fixed positive width, compare every column of the strictly positive transfer
matrix with a supplied positive eigenvector. Multiplication by nonnegative powers
preserves the comparison. Summing the diagonal bounds gives the same exponential
rate for every height, without a parity restriction. The outer width limit uses
the explicit Onsager spectral identity as a hypothesis. Neither construction of
the eigenpair nor diagonalization is assumed to follow from a finite-size test.
-/

open Matrix Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

private theorem positive_trace_bounds {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (v : ι → ℝ) (r : ℝ) (ht : ∀ i j, 0 < T i j)
    (hv : ∀ i, 0 < v i) (he : T *ᵥ v = r • v) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ n : ℕ,
      a * r ^ n ≤ trace (T ^ (n+1)) ∧ trace (T ^ (n+1)) ≤ b * r ^ n := by
  let ratio := fun ij : ι × ι => T ij.1 ij.2 / v ij.1
  obtain ⟨lo, hlo⟩ := Finite.exists_min ratio
  obtain ⟨hi, hhi⟩ := Finite.exists_max ratio
  have hsum : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have hr (p : ι × ι) : 0 < ratio p := div_pos (ht _ _) (hv _)
  refine ⟨ratio lo * ∑ i, v i, ratio hi * ∑ i, v i,
    mul_pos (hr lo) hsum, mul_pos (hr hi) hsum, ?_⟩
  intro n
  have hn : ∀ i j, 0 ≤ (T ^ n) i j := by
    induction n with
    | zero => intro i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (ht l j).le
  have hp : (T ^ n) *ᵥ v = r ^ n • v := by
    clear hn
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mulVec_mulVec, he, mulVec_smul, ih, smul_smul, pow_succ']
  have total (c : ℝ) :
      (c * ∑ i, v i) * r ^ n = ∑ i, ∑ j, (T ^ n) i j * (c * v j) := by
    calc
      _ = ∑ i, c * ((T ^ n) *ᵥ v) i := by
        rw [hp]
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
  rw [total, total, pow_succ, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  constructor
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((le_div_iff₀ (hv j)).mp (hlo (j,i))) (hn i j)
  · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((div_le_iff₀ (hv j)).mp (hhi (j,i))) (hn i j)

/-- The transfer eigenvalue determines the height limit of the actual spin partition sum. -/
theorem isingStrip_pressure (w : ℕ) (K r : ℝ) (v : (Fin (w+1) → Bool) → ℝ)
    (hr : 0 < r) (hv : ∀ i, 0 < v i) (he : isingTorusTransfer w K *ᵥ v = r • v) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  obtain ⟨a,b,ha,hb,bounds⟩ := positive_trace_bounds (isingTorusTransfer w K) v r
    (fun _ _ => Real.exp_pos _) hv he
  have limit (c : ℝ) (hc : 0 < c) :
      Tendsto (fun h : ℕ => Real.log (c * r ^ h) / ((h : ℝ) + 1)) atTop (𝓝 (Real.log r)) := by
    have h := (tendsto_const_nhds (x := Real.log r)).add
      ((tendsto_const_nhds (x := Real.log c - Real.log r)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards with n
    rw [Real.log_mul hc.ne' (pow_pos hr n).ne', Real.log_pow]
    field_simp
    <;> ring
  suffices h : Tendsto (fun n : ℕ => Real.log (isingTorusPartition w n K) / ((n : ℝ) + 1))
      atTop (𝓝 (Real.log r)) from h.div_const _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (limit a ha) (limit b hb) ?_ ?_
  · intro n
    dsimp only
    rw [isingTorusPartition_eq_trace]
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos ha (pow_pos hr n)) (bounds n).1)
      (by positivity)
  · intro n
    dsimp only
    rw [isingTorusPartition_eq_trace]
    exact div_le_div_of_nonneg_right (Real.log_le_log
      ((mul_pos ha (pow_pos hr n)).trans_le (bounds n).1) (bounds n).2) (by positivity)

/-- Iterated thermodynamic limit, conditional on the finite-width positive eigenpair
and the Onsager–Kaufman eigenvalue formula. -/
theorem isingTorus_iterated_pressure (K : ℝ) (hK : 0 < K) (r : ℕ → ℝ)
    (v : ∀ w : ℕ, (Fin (w+1) → Bool) → ℝ)
    (hr : ∀ w, 0 < r w) (hv : ∀ w i, 0 < v w i)
    (he : ∀ w, isingTorusTransfer w K *ᵥ v w = r w • v w)
    (hspec : ∀ w : ℕ, Real.log (r w) =
      ((w : ℝ) + 1) / 2 * Real.log (2 * Real.sinh (2 * K)) +
      (1 / 2 : ℝ) * ∑ j ∈ Finset.range (w + 1),
        onsagerDispersion K (((j : ℝ) + 1 / 2) / ((w : ℝ) + 1))) :
    ∃ pressure : ℕ → ℝ,
      (∀ w, Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) /
        ((h : ℝ) + 1) / ((w : ℝ) + 1)) atTop (𝓝 (pressure w))) ∧
      Tendsto pressure atTop (𝓝 (Real.log (2 * Real.sinh (2 * K)) / 2 +
        (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, onsagerDispersion K t))) := by
  exact ⟨fun w => Real.log (r w) / ((w : ℝ) + 1),
    fun w => isingStrip_pressure w K (r w) (v w) (hr w) (hv w) (he w),
    onsagerPressure_tendsto_of_transferSpectrum K hK r hspec⟩

end CoelestisStatements.CriticalPhenomena
