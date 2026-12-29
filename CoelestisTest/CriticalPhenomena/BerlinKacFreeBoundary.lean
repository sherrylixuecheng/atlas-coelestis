import Coelestis.CriticalPhenomena.BerlinKacFreeBoundary

/-!
# Tests for CP-19.9–CP-19.14 · free-boundary boxes give the Berlin–Kac free energy

* Known answers: the one-site box has the single gap `1 - cos (π/2) = 1`; the two-site chain
  `{0, 1}` has the sine gaps `1 - cos (π/3) = 1/2` and `1 - cos (2π/3) = 3/2` (path eigenvalues
  `±1`).
* Non-vacuity: the comparison bound at `d = 2`, `L = 3`, `β = 1`; the box limit in `d = 1`; the
  real-space free-boundary limit in `d = 2`; the real-space comparison at `d = 3`.
* Both directions of the free-boundary transition: the free-boundary limit `β d + f(2β)`
  (hypothesis discharged by CP-19.12) is analytic on `(0, ∞)` in `d = 1` and not in `d = 3`.
-/

set_option autoImplicit false

namespace Coelestis.CriticalPhenomena.Test

open MeasureTheory Filter Real
open scoped Topology

/-- Known answer: one site, `g_box = 1 - cos (π/2) = 1`. -/
example : berlinKacBoxGap 1 0 (fun _ => 0) = 1 := by
  simp only [berlinKacBoxGap, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_add,
    mul_one]
  rw [Real.cos_pi_div_two]
  norm_num

/-- Known answer: two-site chain, lowest mode `1 - cos (π/3) = 1/2`. -/
example : berlinKacBoxGap 1 1 (fun _ => 0) = 1 / 2 := by
  simp only [berlinKacBoxGap, Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_add,
    mul_one, Nat.cast_one]
  rw [show (π : ℝ) / (1 + 2) = π / 3 by norm_num, Real.cos_pi_div_three]
  norm_num

/-- Known answer: two-site chain, upper mode `1 - cos (2π/3) = 3/2`. -/
example : berlinKacBoxGap 1 1 (fun _ => 1) = 3 / 2 := by
  simp only [berlinKacBoxGap, Fin.sum_univ_one, Fin.val_one, Nat.cast_one]
  rw [show (π : ℝ) * (1 + 1) / (1 + 2) = π - π / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  norm_num

/-- Comparison bound at `d = 2`, `L = 3`, `β = 1`. -/
example : |(Real.log (berlinKacHardPartition
          (fun k : Fin 2 → Fin (3 + 1) => -(1 * berlinKacBoxGap 2 3 k))) +
        (Fintype.card (Fin 2 → Fin (3 + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin 2 → Fin (3 + 1)))) /
        (Fintype.card (Fin 2 → Fin (3 + 1)) : ℝ) -
      (Real.log (berlinKacHardPartition
          (fun k : Fin 2 → Fin (3 + 1) => -(1 * berlinKacTorusGap 2 3 k))) +
        (Fintype.card (Fin 2 → Fin (3 + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin 2 → Fin (3 + 1)))) /
        (Fintype.card (Fin 2 → Fin (3 + 1)) : ℝ)| ≤
      |(1 : ℝ)| * (2 : ℕ) * π / (2 * ((3 : ℕ) + 2)) :=
  berlinKac_box_torus_freeEnergy_sub_le 2 3 1

/-- Box limit in `d = 1` at `β = 1`. -/
example : Tendsto (fun L : ℕ =>
        (Real.log (berlinKacHardPartition
            (fun k : Fin 1 → Fin (L + 1) => -(1 * berlinKacBoxGap 1 L k))) +
          (Fintype.card (Fin 1 → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin 1 → Fin (L + 1)))) /
          (Fintype.card (Fin 1 → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (berlinKacVariationalFreeEnergy 1 1 / 2 + Real.log (2 * π / 1) / 2)) :=
  berlinKac_box_freeEnergy_limit_formula 1 le_rfl 1 one_pos

/-- Real-space free-boundary limit in `d = 2` at `β = 1`. -/
example : Tendsto (fun L : ℕ =>
        (Real.log (berlinKacBoxNNPartition 2 L 1) +
          (Fintype.card (Fin 2 → Fin (L + 1)) : ℝ) / 2 *
            Real.log (Fintype.card (Fin 2 → Fin (L + 1)))) /
          (Fintype.card (Fin 2 → Fin (L + 1)) : ℝ)) atTop
      (𝓝 (1 * (2 : ℕ) + (berlinKacVariationalFreeEnergy 2 (2 * 1) / 2 +
        Real.log (2 * π / (2 * 1)) / 2))) :=
  berlinKac_box_nn_freeEnergy_limit_formula 2 (by norm_num) 1 one_pos

/-- Real-space comparison of free and periodic boundary conditions, `d = 3`, `L = 5`. -/
example : |(Real.log (berlinKacBoxNNPartition 3 5 2) +
        (Fintype.card (Fin 3 → Fin (5 + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin 3 → Fin (5 + 1)))) /
        (Fintype.card (Fin 3 → Fin (5 + 1)) : ℝ) -
      (Real.log (berlinKacTorusNNPartition 3 5 2) +
        (Fintype.card (Fin 3 → Fin (5 + 1)) : ℝ) / 2 *
          Real.log (Fintype.card (Fin 3 → Fin (5 + 1)))) /
        (Fintype.card (Fin 3 → Fin (5 + 1)) : ℝ)| ≤
      |(2 : ℝ)| * (3 : ℕ) * π / ((5 : ℕ) + 2) :=
  berlinKac_box_torus_nn_freeEnergy_sub_le 3 5 2

/-- Free boundary, `d = 1`: the limit `β d + f(2β)` is analytic on `(0, ∞)`. -/
example : ∀ β : ℝ, 0 < β → AnalyticAt ℝ (fun b : ℝ => b * (1 : ℕ) +
    (berlinKacVariationalFreeEnergy 1 (2 * b) / 2 + Real.log (2 * π / (2 * b)) / 2)) β :=
  (berlinKac_box_nn_physicalFreeEnergy_analytic_iff 1 le_rfl _
    (fun β hβ => berlinKac_box_nn_freeEnergy_limit_formula 1 le_rfl β hβ)).2 (by norm_num)

/-- Free boundary, `d = 3`: not analytic on `(0, ∞)`. -/
example : ¬ ∀ β : ℝ, 0 < β → AnalyticAt ℝ (fun b : ℝ => b * (3 : ℕ) +
    (berlinKacVariationalFreeEnergy 3 (2 * b) / 2 + Real.log (2 * π / (2 * b)) / 2)) β :=
  fun h => by
    have := (berlinKac_box_nn_physicalFreeEnergy_analytic_iff 3 (by norm_num) _
      (fun β hβ => berlinKac_box_nn_freeEnergy_limit_formula 3 (by norm_num) β hβ)).1 h
    omega

end Coelestis.CriticalPhenomena.Test
