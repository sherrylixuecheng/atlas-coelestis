import Coelestis.CriticalPhenomena.IsingUniformStripError
import Coelestis.CriticalPhenomena.IsingStripPressure

/-!
# CP-05 · Tests for the uniform finite-height error of the Ising torus

* Non-vacuity: the row-ratio comparison at `K = 0`; the trace column bound on the
  all-ones transfer matrix with Perron vector `(1, 1)`, eigenvalue 2 and ratio 1.
* Known answer: on a single site at zero coupling the torus has two configurations, so
  the periodic pressure is `log 2`.
* The uniform-error theorem at `K = 0` has zero error, so its limit must be `log 2`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena

open Matrix

example (w : ℕ) (a b c : Fin (w+1) → Bool) :
    isingTorusTransfer w 0 a b ≤ isingTorusTransfer w 0 a c := by
  simpa using ising_target_row_ratio w 0 a b c

example (h : ℕ) :
    (2:ℝ)^(h+1) ≤ 1 * trace ((!![1,1;1,1] : Matrix (Fin 2) (Fin 2) ℝ)^(h+1)) ∧
    trace ((!![1,1;1,1] : Matrix (Fin 2) (Fin 2) ℝ)^(h+1)) ≤ 1 * (2:ℝ)^(h+1) := by
  apply ising_trace_column_bound _ (fun _ => 1)
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num
  · intro i; norm_num
  · ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num

/-- Known answer: one site, one row, zero coupling gives pressure `log 2`. -/
private theorem pressure_free_site : isingPeriodicPressure 0 0 0 = Real.log 2 := by
  simp [isingPeriodicPressure, isingTorusPartition, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] <;> norm_num

/-- The uniform-error theorem applied at zero coupling pins the limit to `log 2`. -/
example : ∃ p : ℝ, p = Real.log 2 ∧
    ∀ h : ℕ, |isingPeriodicPressure 0 h 0 - p| ≤ 2 * |(0 : ℝ)| / ((h : ℝ) + 1) := by
  obtain ⟨p, hp⟩ := ising_uniform_strip_error 0 0
  refine ⟨p, ?_, hp⟩
  have h0 := hp 0
  rw [pressure_free_site] at h0
  simp only [abs_zero, mul_zero, zero_div] at h0
  linarith [le_abs_self (Real.log 2 - p), neg_abs_le (Real.log 2 - p)]

/-- Width one at coupling K: the self-bond contributes 1 and the vertical bond ±1,
so the transfer matrix is [[e^{2K}, 1], [1, e^{2K}]] with Perron vector (1, 1) and
eigenvalue e^{2K} + 1. -/
private theorem widthOne_eigen (K : ℝ) :
    isingTorusTransfer 0 K *ᵥ (fun _ => (1 : ℝ)) =
      (Real.exp (2 * K) + 1) • (fun _ => (1 : ℝ)) := by
  have hSelf : ∀ x : Fin 1, (Fin.lastCases 0 Fin.succ x : Fin 1) = x :=
    fun _ => Subsingleton.elim _ _
  funext a
  simp only [Matrix.mulVec, dotProduct, mul_one, isingTorusTransfer, Fin.sum_univ_one,
    hSelf, Pi.smul_apply, smul_eq_mul]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp only [Fintype.sum_bool, Equiv.funUnique_symm_apply, uniqueElim_const]
  cases ha : a 0 <;>
    simp [ha, CondensedMatter.IsingModel.spin] <;> ring_nf

open Filter in
open scoped Topology in
/-- Known answer at nonzero coupling K = 1, width one: the constant supplied by the
uniform-error theorem is the pressure log(e² + 1) obtained from the explicit Perron
eigenvalue e² + 1 of the 2×2 transfer matrix. -/
example : ∃ p : ℝ, p = Real.log (Real.exp 2 + 1) ∧
    ∀ h : ℕ, |isingPeriodicPressure 0 h 1 - p| ≤ 2 * |(1 : ℝ)| / ((h : ℝ) + 1) := by
  obtain ⟨p, hp⟩ := ising_uniform_strip_error 0 1
  refine ⟨p, ?_, hp⟩
  have hBound : Tendsto (fun h : ℕ => 2 * |(1 : ℝ)| / ((h : ℝ) + 1)) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [div_eq_mul_inv] using this.const_mul 2
  have hLimit : Tendsto (fun h : ℕ => isingPeriodicPressure 0 h 1) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun h => by simpa using hp h) hBound
  have hExact := isingStrip_pressure 0 1 (Real.exp (2 * 1) + 1) (fun _ => 1) (by positivity)
    (fun _ => one_pos) (widthOne_eigen 1)
  have hEq := tendsto_nhds_unique hLimit (by simpa [isingPeriodicPressure] using hExact)
  simpa using hEq

end Coelestis.CriticalPhenomena
