import Coelestis.NuclearPhysics.FermiGasSymmetryEnergy

/-!
# Tests for NP-13 · Fermi-gas model of the nucleus

1. **The hypotheses can hold together**: `m = 1`, `V₀ = 1`, `N = 2`, `Z = 1` satisfy every
   hypothesis of `symmetryEnergy_bounds` (here `x = (N − Z)/(N + Z) = 1/3`). The separate
   endpoint check below tests `|x| ≤ 1` at `x = 1`.
2. **Known answer**: in the volume `V = 3π²` a single fermion (`N = 1`) has `k_F = 1`; with
   `m = ħ = 1`, `E_F = 1/2` and the kinetic energy is `(3/5)·1·(1/2) = 3/10`.
3. **Known answer**: `R(0) = 0`; a symmetric nucleus (`N = Z`) has kinetic energy exactly
   `(3/5) ε_F A`, with no symmetry-energy term.
-/

namespace Coelestis.NuclearPhysics.Test

open Real

/-- Test 1: the hypotheses of the symmetry-energy bound hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 2 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) < 2 + 1 := by
  norm_num

example := symmetryEnergy_bounds (m := 1) (V₀ := 1) (N := 2) (Z := 1) 1 one_pos one_pos
  (by norm_num) (by norm_num) (by norm_num)

example := fiveThirdsRemainder_bounds (x := 1) (by norm_num)

/-- Test 2: `k_F = 1` for one fermion in the volume `3π²`. -/
example : fermiMomentum (3 * π ^ 2) 1 = 1 := by
  have : 3 * π ^ 2 * 1 / (3 * π ^ 2) = 1 := by field_simp
  rw [fermiMomentum, this, one_rpow]

/-- Test 2: the kinetic energy of that fermion is `3/10` for `m = ħ = 1`. -/
example : fermiGasEnergy 1 1 (3 * π ^ 2) 1 = 3 / 10 := by
  have hk : fermiMomentum (3 * π ^ 2) 1 = 1 := by
    have : 3 * π ^ 2 * 1 / (3 * π ^ 2) = 1 := by field_simp
    rw [fermiMomentum, this, one_rpow]
  rw [fermiGasEnergy_eq 1 1 (by positivity) zero_le_one, hk, fermiEnergy]
  norm_num

/-- Test 3: `R(0) = 0`. -/
example : fiveThirdsRemainder 0 = 0 := by
  simp [fiveThirdsRemainder]; norm_num

/-- Test 3: a symmetric nucleus (`N = Z = 1`, `A = 2`) has kinetic energy `(3/5) ε_F · 2`. -/
example (m ħ : ℝ) :
    nucleusKineticEnergy m ħ 1 1 1 = 3 / 5 * symmetricFermiEnergy m ħ 1 * 2 := by
  rw [nucleusKineticEnergy_eq m ħ one_pos zero_le_one zero_le_one (by norm_num)]
  norm_num
  ring

end Coelestis.NuclearPhysics.Test
