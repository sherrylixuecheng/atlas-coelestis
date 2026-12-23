import Coelestis.AdvancedQuantum.LandauLevels

/-!
# Tests for QA-37 · Landau levels

1. **The hypotheses can hold together**: `m = e = B = 1` satisfies `0 < m`, `0 < e`, `0 < B`, and
   the lowest-level states are `C²`.
2. **Known answers**: `ω_c = e B / m` gives `ω_c = 1/2` for `m = 2`, `e = B = 1`, so the lowest
   Landau level is `ħ/4`; neighbouring levels are `ħ ω_c` apart; the guiding centre of `k = 0` is
   the origin and `ψ_{0,0}(x, y) = φ₀(x)`; `Π_y` (Landau gauge) maps the constant `1` to `−e B x`;
   `ψ_0 = e^{−eB(x²+y²)/(4ħ)}` and `ψ_j(0, 0) = 0` for `j ≥ 1`; the ladder normalization squares to
   `1/(2ħeB)`.
3. **The theorems applied**: Landau-gauge lowest level, the commutator for the lowest-level
   states, the `L²` lowest Landau level and its infinite degeneracy for `m = e = B = 1`.
-/

open Complex QuantumMechanics.OneDimension Constants

namespace Coelestis.AdvancedQuantum.Test

private theorem hypotheses_consistent : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 :=
  ⟨one_pos, one_pos, one_pos⟩

private theorem lowestLevelState_contDiff : ContDiff ℝ 2 (Function.uncurry (lowestLevelState 1 1 3)) :=
  contDiff_lowestLevelState 1 1 3

private theorem cyclotronFrequency_example : cyclotronFrequency 2 1 1 = 1 / 2 := by
  norm_num [cyclotronFrequency]

private theorem landauLevel_zero_example : landauLevel 2 1 1 0 = (ℏ : ℝ) / 4 := by
  norm_num [landauLevel, cyclotronFrequency]
  ring

example : landauLevel 2 1 1 1 - landauLevel 2 1 1 0 = (ℏ : ℝ) / 2 := by
  calc
    landauLevel 2 1 1 1 - landauLevel 2 1 1 0 = (ℏ : ℝ) * cyclotronFrequency 2 1 1 :=
      landauLevel_spacing 2 1 1 0
    _ = (ℏ : ℝ) / 2 := by rw [cyclotronFrequency_example]; ring

private theorem guidingCentre_zero (e B : ℝ) : guidingCentre e B 0 = 0 := by
  simp [guidingCentre]

private theorem landauState_zero_zero (x y : ℝ) :
    landauState 1 1 1 one_pos one_pos one_pos 0 0 x y =
      (cyclotronOscillator 1 1 1 one_pos one_pos one_pos).eigenfunction 0 x := by
  simp [landauState, guidingCentre]

private theorem kineticY_one (e B x y : ℝ) :
    kineticY 0 e B (fun _ _ => 1) x y = -((e * B * x : ℝ) : ℂ) := by
  simp [kineticY, partialY]

private theorem lowestLevelState_zero (e B x y : ℝ) :
    lowestLevelState e B 0 x y = (Real.exp (-(e * B / (4 * (ℏ : ℝ))) * (x ^ 2 + y ^ 2)) : ℂ) := by
  simp [lowestLevelState]

private theorem lowestLevelState_origin (e B : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    lowestLevelState e B j 0 0 = 0 := by
  simp [lowestLevelState, zero_pow (by omega : j ≠ 0)]

private theorem ladderScale_sq_example : (ladderScale 1 1 : ℂ) ^ 2 * (2 * (ℏ : ℝ)) = 1 := by
  simpa using ladderScale_sq 1 1 one_pos one_pos

private theorem landau_gauge_lowest_level (x y : ℝ) :
    magneticHamiltonian 0 1 1 1 (landauState 1 1 1 one_pos one_pos one_pos 0 0) x y =
      (ℏ : ℝ) / 2 * landauState 1 1 1 one_pos one_pos one_pos 0 0 x y := by
  rw [magneticHamiltonian_landauState]
  simp only [landauLevel, cyclotronFrequency]
  push_cast
  ring

private theorem commutator_on_lowest_level (x y : ℝ) :
    kineticX (1 / 2) 1 1 (kineticY (1 / 2) 1 1 (lowestLevelState 1 1 2)) x y -
        kineticY (1 / 2) 1 1 (kineticX (1 / 2) 1 1 (lowestLevelState 1 1 2)) x y =
      I * (ℏ : ℝ) * 1 * 1 * lowestLevelState 1 1 2 x y :=
  kinetic_commutator (1 / 2) 1 1 (contDiff_lowestLevelState 1 1 2) x y

private theorem symmetric_gauge_lowest_level (j : ℕ) (x y : ℝ) :
    magneticHamiltonian (1 / 2) 1 1 1 (lowestLevelState 1 1 j) x y =
      (ℏ : ℝ) / 2 * lowestLevelState 1 1 j x y := by
  rw [magneticHamiltonian_lowestLevelState 1 1 1 one_pos one_pos]
  simp only [landauLevel, cyclotronFrequency]
  push_cast
  ring

private theorem lowest_level_in_L2 (j : ℕ) :
    MeasureTheory.MemLp (Function.uncurry (lowestLevelState 1 1 j)) 2
      (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)) :=
  lowestLevelState_memLp 1 1 one_pos one_pos j

private theorem lowest_level_degenerate :
    LinearIndependent ℂ (fun j : ℕ => lowestLevelState 1 1 j) :=
  lowestLevelState_linearIndependent 1 1

private theorem landau_gauge_degenerate :
    LinearIndependent ℂ (fun k : ℝ => landauState 1 1 1 one_pos one_pos one_pos 0 k) :=
  landauState_linearIndependent 1 1 1 one_pos one_pos one_pos 0

end Coelestis.AdvancedQuantum.Test
