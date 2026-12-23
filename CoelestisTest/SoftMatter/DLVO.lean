import Coelestis.SoftMatter.DLVO

/-!
# Tests for PS-09 · DLVO plate–plate potential

1. **The hypotheses can hold together** (the statements are not vacuous): with `A = 48π`, `κ = 1`
   one has `Z_c = e²`; `Z = e²/2` satisfies `0 < Z < Z_c` (no barrier) and `Z = 2e²` satisfies
   `Z > Z_c` (barrier), and `D = 2` with `Z = e²` satisfies the critical condition `κD = 2`.
2. **Known answers**:
   * `Z_c(48π, 1) = e²`, and directly from the definition, for `A = 48π`, `κ = 1`, `Z = e²`:
     `V(2) = −48π/(12π·4) + e² e^{−2} = −1 + 1 = 0`;
   * the derivative there, `A/(6πD³) − κZe^{−κD} = 48π/(48π) − e² e^{−2} = 0`;
   * for `Z = 2e²` the barrier value at `D = 2` is `V(2) = −1 + 2 = 1`.
-/

namespace Coelestis.SoftMatter.DLVOTest

open Real Coelestis.SoftMatter

private lemma exp2_mul_expneg2 : exp 2 * exp (-(1 * 2)) = 1 := by
  rw [← exp_add]; norm_num

/-- Known answer: `Z_c = e²` for `A = 48π`, `κ = 1`. -/
private theorem criticalZ_example : dlvoCriticalZ (48 * π) 1 = exp 2 := by
  unfold dlvoCriticalZ
  have : (π : ℝ) ≠ 0 := pi_ne_zero
  field_simp

/-- Known answer: `V(2) = 0` at the critical prefactor, computed from the definition. -/
private theorem potential_critical_example : dlvoPotential (48 * π) (exp 2) 1 2 = 0 := by
  unfold dlvoPotential
  have : (π : ℝ) ≠ 0 := pi_ne_zero
  rw [exp2_mul_expneg2]
  field_simp
  ring

/-- Known answer: `V(2) = 1` for `Z = 2e²`, computed from the definition. -/
private theorem potential_barrier_example : dlvoPotential (48 * π) (2 * exp 2) 1 2 = 1 := by
  unfold dlvoPotential
  have : (π : ℝ) ≠ 0 := pi_ne_zero
  rw [mul_assoc 2, exp2_mul_expneg2]
  field_simp
  ring

/-- Known answer: the derivative formula gives `V'(2) = 0` at the critical prefactor. -/
private theorem deriv_critical_example : deriv (dlvoPotential (48 * π) (exp 2) 1) 2 = 0 := by
  rw [(dlvoPotential_hasDerivAt _ _ _ (by norm_num : (2 : ℝ) ≠ 0)).deriv]
  have : (π : ℝ) ≠ 0 := pi_ne_zero
  rw [one_mul, exp2_mul_expneg2]
  field_simp
  ring

/-- Non-vacuity of `dlvo_critical_iff`: the right-hand side holds at `D = 2`, so the theorem
yields `V(2) = V'(2) = 0`, agreeing with the direct computations above. -/
example : dlvoPotential (48 * π) (exp 2) 1 2 = 0 ∧
    deriv (dlvoPotential (48 * π) (exp 2) 1) 2 = 0 :=
  (dlvo_critical_iff (by positivity) one_pos (by norm_num)).2
    ⟨by norm_num, criticalZ_example.symm⟩

/-- Non-vacuity of `dlvo_noBarrier_of_lt`: `Z = e²/2` lies strictly between `0` and `Z_c`. -/
example : ∀ D > 0, dlvoPotential (48 * π) (exp 2 / 2) 1 D < 0 :=
  dlvo_noBarrier_of_lt (by positivity) (by positivity) one_pos
    (by rw [criticalZ_example]; linarith [exp_pos 2])

/-- Non-vacuity of `dlvo_barrier_of_gt`: `Z = 2e² > Z_c`. -/
example : ∃ D > 0, 0 < dlvoPotential (48 * π) (2 * exp 2) 1 D :=
  dlvo_barrier_of_gt one_pos (by rw [criticalZ_example]; linarith [exp_pos 2])

/-- Non-vacuity of the asymptotic statements with `A = 48π`, `Z = κ = 1`. -/
example : ∃ D₀ > 0, ∀ D ≥ D₀, dlvoPotential (48 * π) 1 1 D < 0 :=
  dlvoPotential_neg_of_large 1 (by positivity) one_pos

end Coelestis.SoftMatter.DLVOTest
