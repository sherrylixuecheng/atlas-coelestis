import Coelestis.SoftMatter.MaierSaupeStationarity

/-! A one-node quadrature at a zero of P₂ has zero mean and stationary order parameter zero. -/

set_option autoImplicit false

namespace Coelestis.SoftMatter

private def unitWeight (_ : Unit) : ℝ := 1
private def zeroOrder (_ : Unit) : ℝ := 0

example : maierSaupeMean unitWeight zeroOrder 1 0 = 0 := by
  simp [maierSaupeMean, zeroOrder]

example : deriv (maierSaupeEnergy unitWeight zeroOrder 1) 0 = 0 := by
  apply (maierSaupe_stationary_iff unitWeight zeroOrder 1 0 (by simp [unitWeight])
    zero_lt_one).2
  simp [maierSaupeMean, zeroOrder]

/-- A two-node quadrature with non-zero `P₂` values `1` and `−1/2` and weights `1, 2`. -/
private def twoWeight : Fin 2 → ℝ := ![1, 2]
private noncomputable def twoOrder : Fin 2 → ℝ := ![1, -1 / 2]

private theorem twoWeight_pos (i : Fin 2) : 0 < twoWeight i := by
  fin_cases i <;> norm_num [twoWeight]

/-- With these weights the isotropic state `s = 0` is self-consistent (`(1 − 1/2 · 2)/3 = 0`),
so the theorem gives a stationary point there. -/
example : deriv (maierSaupeEnergy twoWeight twoOrder 1) 0 = 0 := by
  apply (maierSaupe_stationary_iff twoWeight twoOrder 1 0 twoWeight_pos one_pos).2
  norm_num [maierSaupeMean, maierSaupePartition, twoWeight, twoOrder, Fin.sum_univ_two]

/-- At `s = 1` the predicted order parameter is a weighted average of `1` and `−1/2` with positive
weight on `−1/2`, hence below `1`; by the theorem `s = 1` is not stationary. -/
example : deriv (maierSaupeEnergy twoWeight twoOrder 1) 1 ≠ 0 := by
  intro h
  have hs := (maierSaupe_stationary_iff twoWeight twoOrder 1 1 twoWeight_pos one_pos).1 h
  simp only [maierSaupeMean, maierSaupePartition, twoWeight, twoOrder, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  have h1 := Real.exp_pos (1 * 1 * 1)
  have h2 := Real.exp_pos (1 * 1 * (-1 / 2))
  rw [eq_div_iff (by positivity)] at hs
  nlinarith

end Coelestis.SoftMatter
