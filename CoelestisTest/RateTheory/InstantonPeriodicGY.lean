import Coelestis.RateTheory.InstantonPeriodicGY

/-!
# Tests for the discrete periodic Gel'fand–Yaglom identity (RT-13)

* Known answer: the `3 × 3` cyclic matrix with diagonal `3` and off-diagonal `−1` has
  determinant `16` (eigenvalues `1, 4, 4`), and the corner expansion gives `21 − 3 − 2 = 16`.
* Known answer: for the free ring (`W = 0`, `m = Δτ = 1`, three beads) the transfer product has
  trace `2`, so the periodic determinant vanishes (the constant zero mode).
* Non-vacuity of `periodic_primedDet_eq_limit`: the free ring has an eigenvalue `0`.
-/

set_option autoImplicit false

open Filter Topology Matrix

namespace CoelestisTest.RateTheory

open Coelestis.RateTheory

/-- Known answer: `det` of the cyclic matrix `circ(3, −1, −1)` is `16`. -/
theorem cyclic_three_det : (cyclicTridiag 3 (fun _ => 3) (-1)).det = 16 := by
  rw [det_fin_three]
  simp [cyclicTridiag]
  norm_num

/-- Known answer: the corner expansion for the same matrix, `det T₃ − det T₁ − 2 = 16`. -/
theorem cyclic_three_corner :
    (tridiag 3 (fun _ => 3) (-1)).det - (-1) ^ 2 * (tridiag 1 (fun _ => 3) (-1)).det -
      2 * (-(-1 : ℝ)) ^ 3 = 16 := by
  rw [det_fin_three, det_fin_one]
  simp [tridiag]
  norm_num

/-- Known answer: the free three-bead transfer product has trace `2`. -/
theorem free_transfer_trace : (transferProd 1 1 (fun _ => 0) 3).trace = 2 := by
  simp [transferProd, transferMatrix, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

/-- Known answer: the free three-bead periodic matrix is singular. -/
theorem free_periodic_det : (periodicJacobiMatrix 3 1 1 (fun _ => 0)).det = 0 := by
  have h := periodic_gelfand_yaglom_discrete 1 1 (fun _ => 0) one_ne_zero one_ne_zero 0
  rw [free_transfer_trace] at h
  simpa using h

/-- Non-vacuity: the free ring has an exact zero mode, so the primed-determinant limit applies. -/
theorem free_ring_primed_limit :
    ∃ i₀ : Fin 3, (periodicJacobi_isHermitian 3 1 1 (fun _ => 0)).eigenvalues i₀ = 0 ∧
      Tendsto (fun ε : ℝ => (1 / 1 ^ 2 : ℝ) ^ (0 + 3) *
          ((transferProd 1 1 (fun t => (fun _ => (0 : ℝ)) t + ε) (0 + 3)).trace - 2) / ε)
        (𝓝[≠] 0) (𝓝 (primedDet (periodicJacobi_isHermitian 3 1 1 (fun _ => 0)) i₀)) := by
  have hDet := (periodicJacobi_isHermitian 3 1 1 (fun _ => 0)).det_eq_prod_eigenvalues
  rw [free_periodic_det] at hDet
  obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.1 hDet.symm
  have hZero : (periodicJacobi_isHermitian 3 1 1 (fun _ => 0)).eigenvalues i₀ = 0 := by
    simpa using hi₀
  exact ⟨i₀, hZero, periodic_primedDet_eq_limit 1 1 (fun _ => 0) one_ne_zero one_ne_zero 0 i₀
    hZero⟩

end CoelestisTest.RateTheory
