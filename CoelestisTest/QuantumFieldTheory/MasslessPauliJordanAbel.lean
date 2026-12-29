import Coelestis.QuantumFieldTheory.MasslessPauliJordanAbel

/-!
QF-01 · A nonzero pointwise value on the regulated cone and a nonzero
weak time pairing against a bounded sine test.
-/

set_option autoImplicit false

open Coelestis.QuantumFieldTheory Filter MeasureTheory
open scoped Topology BoundedContinuousFunction

private noncomputable def sineTest : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨Real.sin, Real.continuous_sin⟩ 2 (by
    intro x y
    rw [Real.dist_eq]
    change |Real.sin x - Real.sin y| ≤ 2
    exact (abs_sub _ _).trans (by linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one y]))

example : masslessPauliJordanAbel 1 1 1 = 1 / (5 * Real.pi ^ 2) := by
  rw [massless_pauli_jordan_abel_eq 1 1 1 one_pos one_pos]
  norm_num
  ring

example :
    Tendsto (fun ε => ∫ t : ℝ, masslessPauliJordanAbel ε (Real.pi / 2) t * sineTest t)
      (𝓝[>] 0) (𝓝 (1 / Real.pi ^ 2)) := by
  have h := massless_pauli_jordan_time_limit (Real.pi / 2) (by positivity) sineTest
  convert h using 2
  change 1 / Real.pi ^ 2 =
    (Real.sin (Real.pi / 2) - Real.sin (-(Real.pi / 2))) / (4 * Real.pi * (Real.pi / 2))
  rw [Real.sin_neg, Real.sin_pi_div_two]
  ring
