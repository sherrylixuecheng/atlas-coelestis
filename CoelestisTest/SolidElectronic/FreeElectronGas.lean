import Coelestis.SolidElectronic.FreeElectronGas

/-!
# Tests for BS-02 · Sommerfeld free-electron gas

1. **The hypotheses can hold together** (the statements are not vacuous): `k_F = 1 > 0` for the
   lattice limit, and `m = ħ = 1 > 0`, `E = 1/2 ≥ 0` for the continuum identities.
2. **Known answers.**
   * In a cube of side `ℓ = 1` the Born–von Kármán wavevectors are `2π m`; since `2π > 1`, only
     `k = 0` lies in the sphere `|k| ≤ 1`, so `planeWaveCount 1 1 = 1`.
   * With `V = m = ħ = 1`, the states with `|k|²/2 ≤ 1/2` fill the unit ball, and
     `stateCount 1 1 1 (1/2) = 2 · (4π/3)/(2π)³ = 1/(3π²)`.
   * `g(1) = (2)^{3/2}/(2π²) = √2/π²` for `V = m = ħ = 1`.
   * The density `n = 1/(3π²)` has Fermi wavevector `k_F = 1`.
   * `∫₀^{1/2} g = 1/(3π²)` for `V = m = ħ = k_F = 1`, matching `stateCount 1 1 1 (1/2)`.
-/

namespace Coelestis.SolidElectronic.Test

open Real Filter Topology

/-- Test 1a: the lattice limit applies at `k_F = 1`. -/
example : Tendsto (fun ℓ : ℝ => 2 * (planeWaveCount ℓ 1 : ℝ) / ℓ ^ 3) atTop
    (𝓝 (1 / (3 * π ^ 2))) := by
  simpa using tendsto_two_mul_planeWaveCount_div (kF := 1) one_pos

/-- Test 1b: the continuum hypotheses hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) ≤ 1 / 2 := ⟨one_pos, one_pos, by norm_num⟩

/-- Test 2a: in a unit cube only `k = 0` lies in the unit Fermi sphere. -/
private theorem planeWaveCount_one_one : planeWaveCount 1 1 = 1 := by
  have h2pi : 1 < (2 * π / 1) ^ 2 := by nlinarith [pi_gt_three]
  have key : ∀ m : Fin 3 → ℤ,
      (2 * π / 1) ^ 2 * ∑ i, ((m i : ℤ) : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 ↔ m = 0 := by
    intro m
    constructor
    · intro h
      by_contra hm
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm (funext hall)
      have hone : (1 : ℝ) ≤ ((m i : ℤ) : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ m i ^ 2 := by
          have := Int.one_le_abs hi
          nlinarith [abs_mul_abs_self (m i), sq_abs (m i)]
        exact_mod_cast this
      have hsum : ((m i : ℤ) : ℝ) ^ 2 ≤ ∑ j, ((m j : ℤ) : ℝ) ^ 2 :=
        Finset.single_le_sum (f := fun j => ((m j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ i)
      nlinarith
    · rintro rfl
      simp
  rw [planeWaveCount, Nat.card_congr (Equiv.subtypeEquivRight key)]
  exact Nat.card_unique

/-- Test 2b: `stateCount 1 1 1 (1/2) = 1/(3π²)`. -/
example : stateCount 1 1 1 (1 / 2) = 1 / (3 * π ^ 2) := by
  rw [stateCount_eq 1 one_pos one_pos (by norm_num)]
  norm_num

/-- Test 2c: `g(1) = √2/π²` for `V = m = ħ = 1`. -/
example : densityOfStates 1 1 1 1 = √2 / π ^ 2 := by
  rw [densityOfStates, Stoodfast.Physics.StatMech.FermiGas.dosPrefactor,
    Stoodfast.Physics.StatMech.FermiGas.rpow_three_halves (by norm_num)]
  have := pi_pos
  norm_num
  field_simp

/-- Test 2d: the density `1/(3π²)` has Fermi wavevector `1`. -/
example : fermiWavevector (1 / (3 * π ^ 2)) = 1 := by
  have := pi_pos
  exact ((density_eq_iff_fermiWavevector (by positivity) zero_le_one).1 (by norm_num)).symm

/-- Test 2e: `∫₀^{1/2} g = 1/(3π²)` for `V = m = ħ = k_F = 1`. -/
example : ∫ E in (0 : ℝ)..(1 / 2), densityOfStates 1 1 1 E = 1 / (3 * π ^ 2) := by
  have h := integral_densityOfStates_fermiEnergy 1 (m := 1) (hbar := 1) (kF := 1) one_pos one_pos
    zero_le_one
  norm_num at h ⊢
  exact h

end Coelestis.SolidElectronic.Test
