import Coelestis.PhaseTransformations.ScheilEquation

/-!
# Tests for PT-14 · Scheil equation

1. **The hypotheses can hold together**: for `k = 1/2`, `C₀ = 1` the curve
   `C_l(f) = (1 − f)^(−1/2)` satisfies `IsScheilSolution`.
2. **Known answers**: `k = 1` gives a constant solid composition `C_s = C₀`; at `f = 0`,
   `C_s = k C₀`; for `k = 1/2`, `C₀ = 1`, `f = 3/4`, `C_s = 1/2 · (1/4)^(−1/2) = 1/2 · 2 = 1`.
3. **Solute conservation** at `k = 1/2`, `C₀ = 1`, `f = 3/4`: `∫₀^{3/4} C_s + (1/4) · 2 = 1`.
4. **Divergence**: for `k = 1/2`, `C₀ = 1`, `C_l → ∞` as `f → 1⁻`.
-/

namespace Coelestis.PhaseTransformations.Test

open Real Filter Topology

/-- Test 1: the Scheil model with `k = 1/2`, `C₀ = 1` has a solution. -/
example : IsScheilSolution (1 / 2) 1 (scheilLiquid 1 (1 / 2)) :=
  scheilLiquid_isScheilSolution 1 (1 / 2)

/-- Test 2: `k = 1` (no partitioning) gives `C_s = C₀` at every solid fraction. -/
example (C₀ f : ℝ) : scheilSolid C₀ 1 f = C₀ := by
  simp [scheilSolid]

/-- Test 2: at `f = 0` the first solid has composition `k C₀`. -/
example (C₀ k : ℝ) : scheilSolid C₀ k 0 = k * C₀ := by
  simp [scheilSolid]

/-- Test 2: `k = 1/2`, `C₀ = 1`, `f = 3/4`: `(1/4)^(−1/2) = 2`, so `C_s = 1`. -/
example : scheilSolid 1 (1 / 2) (3 / 4) = 1 := by
  have h : ((1 : ℝ) - 3 / 4) ^ ((1 : ℝ) / 2 - 1) = 2 := by
    rw [show (1 : ℝ) - 3 / 4 = 2⁻¹ ^ (2 : ℝ) by norm_num,
      ← rpow_mul (by norm_num)]
    norm_num
  simp only [scheilSolid, h]
  norm_num

/-- Test 2 through the theorem: any solution with `k = 1/2`, `C₀ = 1` has `C_s(3/4) = 1`. -/
example (Cl : ℝ → ℝ) (hSol : IsScheilSolution (1 / 2) 1 Cl) : 1 / 2 * Cl (3 / 4) = 1 := by
  rw [solid_eq_scheil_of_isScheilSolution hSol ⟨by norm_num, by norm_num⟩]
  have h : ((1 : ℝ) - 3 / 4) ^ ((1 : ℝ) / 2 - 1) = 2 := by
    rw [show (1 : ℝ) - 3 / 4 = 2⁻¹ ^ (2 : ℝ) by norm_num,
      ← rpow_mul (by norm_num)]
    norm_num
  simp only [scheilSolid, h]
  norm_num

/-- Test 3: solute conservation at `k = 1/2`, `C₀ = 1`, `f = 3/4`. -/
example : (∫ x in (0 : ℝ)..3 / 4, 1 / 2 * scheilLiquid 1 (1 / 2) x) +
    (1 - 3 / 4) * scheilLiquid 1 (1 / 2) (3 / 4) = 1 :=
  integral_solid_add_liquid_eq (scheilLiquid_isScheilSolution 1 (1 / 2))
    ⟨by norm_num, by norm_num⟩

/-- Test 4: for `k = 1/2 < 1` the liquid composition diverges at the end of solidification. -/
example : Tendsto (scheilLiquid 1 (1 / 2)) (𝓝[<] 1) atTop :=
  tendsto_scheilLiquid_atTop one_pos (by norm_num)

end Coelestis.PhaseTransformations.Test
