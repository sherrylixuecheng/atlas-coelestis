import Coelestis.Intermolecular.LennardJones
import Conjectures.LJ8GlobalMin.LJ8SoundnessKernel

/-!
# Tests for IM-05 · Lennard-Jones potential

1. **The hypotheses can hold together** (the statements are not vacuous): `ε = σ = 1` and `r = 1`
   satisfy `0 < ε`, `0 < σ`, `0 < r`, and `r = 1 ≠ r_m = 2^{1/6}`.
2. **Known answers** for the reduced potential: `V₁,₁(1) = 0` and `V₁,₁(2) = 4(2⁻¹² − 2⁻⁶) = −63/1024`;
   for argon-like parameters `ε = 120`, `σ = 3.4`, `V(σ) = 0` and `V(r_m) = −120`.
3. **Cross-check with the vendored FormalChem pair potential.** FormalChem's cluster files use the
   reduced form `ljPair q = q⁻⁶ − 2q⁻³` in the squared distance `q` (minimum at `q = 1`, depth `−1`).
   With `q = (r/r_m)²` it agrees with ours: `ljPotential ε σ r = ε · ljPair ((r / r_m)²)`.
-/

namespace Coelestis.Intermolecular.Test

open Coelestis.Intermolecular

/-- Test 1: the hypotheses of the shape theorems are satisfiable, including `r ≠ r_m`. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ ljMinimum 1 := by
  refine ⟨one_pos, one_pos, one_pos, ?_⟩
  intro h
  have h2 : (1 : ℝ) < ljMinimum 1 := by
    unfold ljMinimum
    rw [mul_one]
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

/-- Test 2a: the reduced potential vanishes at `r = 1`. -/
example : ljPotential 1 1 1 = 0 := by norm_num [ljPotential]

/-- Test 2b: the reduced potential at `r = 2`. -/
example : ljPotential 1 1 2 = -63 / 1024 := by norm_num [ljPotential]

/-- Test 2c: argon-like parameters (ε/k_B = 120 K, σ = 3.4 Å) via the proved theorems. -/
example : ljPotential 120 3.4 3.4 = 0 :=
  (ljPotential_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)).2 rfl

example : ljPotential 120 3.4 (ljMinimum 3.4) = -120 := ljPotential_ljMinimum (by norm_num)

/-- Test 3: agreement with FormalChem's `ljPair` in the squared reduced distance. -/
private theorem ljPotential_eq_formalChem_ljPair (ε : ℝ) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    ljPotential ε σ r = ε * LJ8SoundnessKernel.ljPair ((r / ljMinimum σ) ^ 2) := by
  have h6 : ljMinimum σ ^ 6 = 2 * σ ^ 6 := by
    rw [ljMinimum, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hm : ljMinimum σ ≠ 0 := by unfold ljMinimum; positivity
  unfold ljPotential LJ8SoundnessKernel.ljPair
  have e1 : ((r / ljMinimum σ) ^ 2)⁻¹ ^ 6 = (ljMinimum σ ^ 6) ^ 2 / r ^ 12 := by
    field_simp
  have e2 : ((r / ljMinimum σ) ^ 2)⁻¹ ^ 3 = ljMinimum σ ^ 6 / r ^ 6 := by
    field_simp
  rw [e1, e2, h6, div_pow, div_pow]
  field_simp
  ring

end Coelestis.Intermolecular.Test
