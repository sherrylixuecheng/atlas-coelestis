import Coelestis.CriticalPhenomena.IsingPerronPressureAssembly

/-!
Tests for the CP-05 Perron pressure assembly.

Non-vacuity of `ising_finite_width_pressure_eq_symmetric_positive_rate`: at zero
coupling and width two the symmetric transfer is the all-ones 4 × 4 matrix, whose
positive eigenpair is (4, 1). Passing it through the diagonal gauge gives the
infinite-temperature pressure log 2 per site, the known answer.
The Onsager spectral identity required by `isingPerron_iterated_pressure` is not
exercised here.
Known answer: the intrarow gauge weight of the all-up width-one row is exp(K/2).
-/

set_option autoImplicit false

open Filter
open scoped Matrix Topology
open Coelestis.CriticalPhenomena

/-- At zero coupling the all-ones vector is a positive eigenvector of the
width-two symmetric transfer with eigenvalue 4 = 2². -/
private lemma isingTestSymmetricEigen :
    isingTransferSymmetric 1 0 *ᵥ (fun _ => (1 : ℝ)) = (4 : ℝ) • (fun _ => (1 : ℝ)) := by
  funext a
  norm_num [Matrix.mulVec, dotProduct, isingTransferSymmetric, isingTransferDiagonal,
    Fintype.card_fun]

-- Non-vacuity witness with a known answer: the gauge-transported Perron rate
-- gives pressure log 2 per site for the free width-two strip.
example : Tendsto (fun h : ℕ => Real.log (isingTorusPartition 1 h 0) / ((h : ℝ) + 1) /
    (((1 : ℕ) : ℝ) + 1)) atTop (𝓝 (Real.log 2)) := by
  have hLim := ising_finite_width_pressure_eq_symmetric_positive_rate 1 0 4
    (fun _ => 1) (by norm_num) (fun _ => one_pos) isingTestSymmetricEigen
  have hVal : Real.log 4 / (((1 : ℕ) : ℝ) + 1) = Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring
  rw [hVal] at hLim
  exact hLim

-- Known answer: the intrarow gauge weight of the all-up width-one row.
example (K : ℝ) : isingTransferDiagonal 0 K (fun _ => true) = Real.exp (K / 2) := by
  simp [isingTransferDiagonal, CondensedMatter.IsingModel.spin]
