import Coelestis.ChemicalEngineering.GraetzGreenOperator

open Coelestis.ChemicalEngineering Set SturmLiouville

-- Known answer: the symmetrized kernel vanishes on the axis row `r = 0` (`w(0) = 0`).
example (s : ℝ) : graetzSymKernel 0 s = 0 := by
  simp [graetzSymKernel, graetzRadialWeight]

-- Known answer: it also vanishes on the wall row `r = 1` (`w(1) = 0`).
example (s : ℝ) : graetzSymKernel 1 s = 0 := by
  simp [graetzSymKernel, graetzRadialWeight]

-- Known answer: `K(1/2, 1/4) = √(3/8) · log 2 · √(15/64)`.
example : graetzSymKernel (1 / 2) (1 / 4) =
    Real.sqrt (3 / 8) * Real.log 2 * Real.sqrt (15 / 64) := by
  rw [graetzSymKernel, graetzLogKernel, max_eq_left (by norm_num), one_div 2, Real.log_inv,
    neg_neg]
  norm_num [graetzRadialWeight]

-- Non-vacuity: the first Graetz eigenvalue gives a genuine eigenvalue `1/q` of the compact
-- symmetric operator, with a nonzero eigenvector.
example : ∃ q : ℝ, graetzSeries q 1 = 0 ∧
    graetzOp (graetzSymMode q) = (1 / q) • graetzSymMode q ∧ graetzSymMode q ≠ 0 ∧
    Module.End.HasEigenvalue (graetzOp : Module.End ℝ HL) (1 / q) := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  exact ⟨q, hWall, graetzOp_mode_eigen q hWall, graetzSymMode_ne_zero q,
    graetzOp_hasEigenvalue q hWall⟩

-- The operator is not the zero operator (it has a nonzero eigenvalue), so the spectral
-- theorem `graetzOp_eigenspaces_dense` is not about a trivial operator.
example : graetzOp ≠ 0 := by
  obtain ⟨q, -, -, hWall, -⟩ := graetz_first_mode_series
  have hq : 0 < q := by linarith [graetz_series_eigenvalue_gt q hWall]
  intro h0
  have h := graetzOp_mode_eigen q hWall
  rw [h0, zero_apply] at h
  have := (smul_eq_zero.mp h.symm).resolve_left (by positivity)
  exact graetzSymMode_ne_zero q this
