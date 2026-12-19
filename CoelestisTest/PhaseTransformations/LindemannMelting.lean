import Coelestis.PhaseTransformations.LindemannMelting

/-!
# Tests for PT-15 · Lindemann melting criterion (Einstein-oscillator version)

1. **The hypotheses can hold together**: `c = 1/10`, `a = M = ω = k = 1` satisfy every positivity
   hypothesis, and the Lindemann criterion then has its unique solution.
2. **Known answers**: with all constants `1` and `c = 1/10`, `T_m = (1/100)/3 = 1/300`; the
   Gaussian second moment at `b = 1/2` is `1`; at `M = ω = k = T = 1` the Boltzmann mean square
   displacement is `3` (equipartition, `3 k T / (M ω²)`), so `u(1) = √3`.
3. **Ordering**: at `T = 1/600 < T_m = 1/300` the solid has not melted, `u < c a`.
4. **Einstein form**: with `ħ = 1`, `Θ_E = ħ ω / k = 1` and `T_m = 1/300` again.
-/

namespace Coelestis.PhaseTransformations.Test

open Real

/-- Test 2: `c = 1/10`, `a = M = ω = k = 1` gives `T_m = 1/300`. -/
example : lindemannTemperature (1 / 10) 1 1 1 1 = 1 / 300 := by
  norm_num [lindemannTemperature]

/-- Test 1: the hypotheses hold together and the melting temperature exists uniquely. -/
example : ∃! T : ℝ, 0 < T ∧ rmsDisplacement 1 1 1 T = 1 / 10 * 1 :=
  existsUnique_lindemannTemperature (by norm_num) one_pos one_pos one_pos one_pos

/-- Test 1/2: the rms displacement at `T_m = 1/300` is exactly `c a = 1/10`. -/
example : rmsDisplacement 1 1 1 (1 / 300) = 1 / 10 := by
  have := rmsDisplacement_lindemannTemperature (c := 1 / 10) (a := 1) (M := 1) (ω := 1) (k := 1)
    (by norm_num) one_pos one_pos one_pos one_pos
  norm_num [lindemannTemperature] at this ⊢
  exact this

/-- Test 2: the uniqueness lemma identifies any solution with `1/300`. -/
example (T : ℝ) (hT : 0 ≤ T) (hu : rmsDisplacement 1 1 1 T = 1 / 10 * 1) : T = 1 / 300 := by
  have := eq_lindemannTemperature_of_rmsDisplacement_eq (by norm_num) one_pos one_pos one_pos
    one_pos hT hu
  norm_num [lindemannTemperature] at this
  exact this

/-- Test 2: Gaussian second moment at `b = 1/2` (unit variance) is `1`. -/
example : (∫ x : ℝ, x ^ 2 * exp (-(1 / 2) * x ^ 2)) / (∫ x : ℝ, exp (-(1 / 2) * x ^ 2)) = 1 := by
  rw [gaussian_second_moment (by norm_num)]
  norm_num

/-- Test 2: per-direction equipartition at unit constants, `⟨x²⟩ = 1`. -/
example : meanSquare1D 1 1 1 1 = 1 := by
  rw [meanSquare1D_eq one_pos one_pos one_pos one_pos]
  norm_num

/-- Test 2: three-dimensional equipartition at unit constants, `⟨|r|²⟩ = 3`, `u = √3`. -/
example : meanSquare3D 1 1 1 1 = 3 ∧ rmsDisplacement 1 1 1 1 = √3 := by
  refine ⟨?_, ?_⟩
  · rw [meanSquare3D_eq one_pos one_pos one_pos one_pos]; norm_num
  · norm_num [rmsDisplacement]

/-- Test 3: below `T_m` the crystal is solid, `u(1/600) < c a`. -/
example : rmsDisplacement 1 1 1 (1 / 600) < 1 / 10 * 1 := by
  rw [rmsDisplacement_lt_iff (by norm_num) one_pos one_pos one_pos one_pos (by norm_num)]
  norm_num [lindemannTemperature]

/-- Test 4: Einstein form with `ħ = 1`, `Θ_E = 1`. -/
example : einsteinTemperature 1 1 1 = 1 ∧
    lindemannTemperature (1 / 10) 1 1 1 1 =
      (1 / 10) ^ 2 * 1 * 1 * einsteinTemperature 1 1 1 ^ 2 * 1 ^ 2 / (3 * 1 ^ 2) :=
  ⟨by norm_num [einsteinTemperature], lindemannTemperature_eq_einstein one_ne_zero one_ne_zero⟩

end Coelestis.PhaseTransformations.Test
