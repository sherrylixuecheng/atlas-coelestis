import Coelestis.PhaseTransformations.SpinodalInstability

/-!
# Tests for PT-13 · Linear spinodal instability

1. **The hypotheses can hold together**: `M = 1`, `κ = 1`, `f'' = −4` satisfy `0 < M`, `0 < κ`,
   `f'' < 0`; the mode `A = 1`, `φ = 0` is non-zero at `x = 0`, so the dispersion-relation
   equivalence applies to it.
2. **Known answer (dispersion relation)**: for `M = 1`, `κ = 1`, `f'' = −4`,
   `R(k) = −k²(−4 + 2k²)`, so `R(1) = 2`, `R(√2) = 0`, `R(2) = −16`.
3. **Known answer (fastest mode)**: `k_m = √(4/4) = 1` and `R(k_m) = M f''²/(8κ) = 2`;
   `k_c = √(4/2) = √2`.
4. **Regular solution (PT-09)**: `Ω = 8`, `kT = 3`, `c = 1/2` gives `f''(1/2) = −16 + 12 = −4 < 0`
   and `3 < 2·8·(1/4) = 4`, so a mode grows; `c = 1/10` gives `3 > 16·(9/100)`, so none grows.
-/

namespace Coelestis.PhaseTransformations.Test

open Real Set

/-- Test 1: the hypotheses hold together. -/
example : (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (-4 : ℝ) < 0 := ⟨by norm_num, by norm_num, by norm_num⟩

/-- Test 1: the mode `cos x` is non-zero at `x = 0`, so it solves the equation exactly for `R = R(1)`. -/
example (R : ℝ) :
    IsLinearCahnHilliardSolution 1 (-4) 1 (spinodalMode 1 R 1 0) ↔ R = 2 := by
  rw [spinodalMode_isLinearCahnHilliardSolution_iff ⟨0, by simp [spinodalMode]⟩]
  norm_num [spinodalGrowthRate]

/-- Test 2: `R(1) = 2`, `R(√2) = 0`, `R(2) = −16` for `M = κ = 1`, `f'' = −4`. -/
example : spinodalGrowthRate 1 (-4) 1 1 = 2 ∧ spinodalGrowthRate 1 (-4) 1 √2 = 0 ∧
    spinodalGrowthRate 1 (-4) 1 2 = -16 := by
  refine ⟨by norm_num [spinodalGrowthRate], ?_, by norm_num [spinodalGrowthRate]⟩
  simp only [spinodalGrowthRate, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- Test 3: `k_m = 1`, `k_c = √2` and `R(k_m) = 2`. -/
example : spinodalFastestWavenumber (-4) 1 = 1 ∧ spinodalCriticalWavenumber (-4) 1 = √2 ∧
    spinodalGrowthRate 1 (-4) 1 (spinodalFastestWavenumber (-4) 1) = 2 := by
  refine ⟨by norm_num [spinodalFastestWavenumber], by norm_num [spinodalCriticalWavenumber], ?_⟩
  rw [spinodalGrowthRate_fastest (by norm_num) (by norm_num)]; norm_num

/-- Test 3: the band `0 < |k| < √2` contains `k = 1` but not `k = 2`. -/
example : 0 < spinodalGrowthRate 1 (-4) 1 1 ∧ ¬ 0 < spinodalGrowthRate 1 (-4) 1 2 := by
  norm_num [spinodalGrowthRate]

/-- Test 4: `f''(1/2) = −4` for `Ω = 8`, `kT = 3`, and the homogeneous mixture is unstable. -/
example : deriv (deriv (regularSolutionFreeEnergy 8 3)) (1 / 2) = -4 ∧
    ∃ k, 0 < spinodalGrowthRate 1 (deriv (deriv (regularSolutionFreeEnergy 8 3)) (1 / 2)) 1 k := by
  refine ⟨?_, ?_⟩
  · rw [deriv_deriv_regularSolutionFreeEnergy 8 3 ⟨by norm_num, by norm_num⟩]; norm_num
  · rw [regularSolution_exists_spinodalGrowthRate_pos_iff (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩]
    norm_num

/-- Test 4: at `c = 1/10` (outside the spinodal) no mode grows. -/
example : ¬ ∃ k, 0 < spinodalGrowthRate 1
    (deriv (deriv (regularSolutionFreeEnergy 8 3)) (1 / 10)) 1 k := by
  rw [regularSolution_exists_spinodalGrowthRate_pos_iff (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩]
  norm_num

end Coelestis.PhaseTransformations.Test
