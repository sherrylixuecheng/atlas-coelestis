import Coelestis.CriticalPhenomena.IsingSpectralPressureBridge

/-! CP-05 · Tests for the finite-width spectral pressure bridge.

At width one (`w = 0`) and zero coupling the row transfer is the all-ones
matrix on the two single-spin rows.  It is diagonalized explicitly by the
symmetric/antisymmetric basis `P` with inverse `Q = Pᵀ / 2`, giving the
spectrum `{2, 0}`; the constant vector is a positive eigenvector for `2`.
Every hypothesis of the bridge theorem is discharged for this data. -/

set_option autoImplicit false
open Matrix Filter
open scoped Topology

namespace CoelestisTest.CriticalPhenomena

open Coelestis.CriticalPhenomena

/-- Sums over single-spin rows split into the up row and the down row. -/
theorem sum_fin_one_bool (f : (Fin 1 → Bool) → ℝ) :
    ∑ a, f a = f (fun _ => true) + f (fun _ => false) := by
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
  rfl

/-- Single-spin rows are determined by their only spin. -/
theorem fin_one_bool_eq_iff (a c : Fin 1 → Bool) : a = c ↔ a 0 = c 0 :=
  ⟨fun h => h ▸ rfl, fun h => funext fun i => by rw [Fin.fin_one_eq_zero i]; exact h⟩

/-- Eigenvector basis: column `up` is `(1, 1)`, column `down` is `(1, -1)`. -/
noncomputable def bridgeP : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ :=
  fun a b => if b 0 then 1 else (if a 0 then 1 else -1)

/-- The inverse basis change `Pᵀ / 2`. -/
noncomputable def bridgeQ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℝ :=
  fun a b => (1 / 2 : ℝ) * (if a 0 then 1 else (if b 0 then 1 else -1))

/-- The spectrum `{2, 0}` of the all-ones two-by-two transfer. -/
noncomputable def bridgeEigen : (Fin 1 → Bool) → ℝ :=
  fun a => if a 0 then 2 else 0

theorem zero_coupling_transfer_entry (a b : Fin 1 → Bool) :
    isingTorusTransfer 0 0 a b = 1 := by
  simp [isingTorusTransfer]

theorem bridgeP_mul_bridgeQ : bridgeP * bridgeQ = 1 := by
  ext a c
  rw [Matrix.mul_apply, sum_fin_one_bool, Matrix.one_apply]
  simp only [bridgeP, bridgeQ]
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl]
    generalize a 0 = s
    cases s <;> norm_num
  · rw [if_neg hac]
    have h0 : a 0 ≠ c 0 := fun h => hac ((fin_one_bool_eq_iff a c).2 h)
    revert h0
    generalize a 0 = s
    generalize c 0 = t
    cases s <;> cases t <;> norm_num

theorem bridgeQ_mul_bridgeP : bridgeQ * bridgeP = 1 := by
  ext a c
  rw [Matrix.mul_apply, sum_fin_one_bool, Matrix.one_apply]
  simp only [bridgeP, bridgeQ]
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl]
    generalize a 0 = s
    cases s <;> norm_num
  · rw [if_neg hac]
    have h0 : a 0 ≠ c 0 := fun h => hac ((fin_one_bool_eq_iff a c).2 h)
    revert h0
    generalize a 0 = s
    generalize c 0 = t
    cases s <;> cases t <;> norm_num

theorem bridge_diagonalizes :
    bridgeQ * isingTorusTransfer 0 0 * bridgeP = Matrix.diagonal bridgeEigen := by
  ext a c
  simp only [Matrix.mul_apply, sum_fin_one_bool, zero_coupling_transfer_entry,
    Matrix.diagonal_apply]
  simp only [bridgeP, bridgeQ, bridgeEigen]
  by_cases hac : a = c
  · subst hac
    rw [if_pos rfl]
    generalize a 0 = s
    cases s <;> norm_num [sum_fin_one_bool]
  · rw [if_neg hac]
    have h0 : a 0 ≠ c 0 := fun h => hac ((fin_one_bool_eq_iff a c).2 h)
    revert h0
    generalize a 0 = s
    generalize c 0 = t
    cases s <;> cases t
    · norm_num [sum_fin_one_bool]
    · norm_num [sum_fin_one_bool]
    · norm_num [sum_fin_one_bool]
      rw [sum_fin_one_bool]
      norm_num
    · norm_num [sum_fin_one_bool]

private theorem zero_coupling_transfer_eigen :
    isingTorusTransfer 0 0 *ᵥ (fun _ => (1 : ℝ)) = (2 : ℝ) • (fun _ => (1 : ℝ)) := by
  funext i
  simp [Matrix.mulVec, dotProduct, isingTorusTransfer, Fintype.card_fun]

/-- Non-vacuity: every hypothesis of the bridge holds for the explicit
diagonalization and Perron eigenpair at `w = 0`, `K = 0`. -/
example (h : ℕ) :
    isingTorusPartition 0 h 0 = ∑ i, bridgeEigen i ^ (h + 1) ∧
      Tendsto (fun n : ℕ => Real.log (isingTorusPartition 0 n 0) /
        ((n : ℝ) + 1) / (((0 : ℕ) : ℝ) + 1)) atTop
        (𝓝 (Real.log 2 / (((0 : ℕ) : ℝ) + 1))) :=
  ising_finite_width_spectral_pressure_bridge 0 h 0 2 bridgeEigen bridgeP bridgeQ
    (fun _ => 1) bridgeP_mul_bridgeQ bridgeQ_mul_bridgeP bridge_diagonalizes
    (by norm_num) (fun _ => one_pos) zero_coupling_transfer_eigen

/-- Known answer: the spectral power sum is `2 ^ (h + 1) + 0 ^ (h + 1)`, which
matches the direct count of `2 ^ (h + 1)` spin columns. -/
example (h : ℕ) : ∑ i, bridgeEigen i ^ (h + 1) = (2 : ℝ) ^ (h + 1) := by
  rw [sum_fin_one_bool]
  simp [bridgeEigen]

example (h : ℕ) : isingTorusPartition 0 h 0 = (2 : ℝ) ^ (h + 1) := by
  simp [isingTorusPartition, Fintype.card_fun]

end CoelestisTest.CriticalPhenomena
