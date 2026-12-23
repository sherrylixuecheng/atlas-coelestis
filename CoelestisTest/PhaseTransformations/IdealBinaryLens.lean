import Coelestis.PhaseTransformations.IdealBinaryLens

/-!
# Tests for the ideal binary lens phase diagram

Catalogue id: PT-?? (proposed extension of PT-09; not registered). Written by Claude Opus 5.5 medium.

1. **Known answer (partition-ratio level)**: `k_A = 1/2`, `k_B = 2` give
   `x_s = (2 − 1)/(2 − 1/2) = 2/3` and `x_l = 1/3`, and this pair satisfies the relations
   `x_l = k_A x_s`, `1 − x_l = k_B (1 − x_s)`.
2. **Known answers (definitions)**: `ΔG = 1 · (1 − 1/2) = 1/2` for `ΔH = 1`, `T_m = 2`, `T = 1`;
   `k = exp(−2(1 − 2)/(1 · 2)) = e` for `ΔH = 2`, `T_m = 1`, `R = 1`, `T = 2`; `μ = G` at `x = 1`.
3. **Non-vacuity of the physical hypotheses**: `R = 1`, `T_A = 2`, `T_B = 1`, `ΔH_A = ΔH_B = 1`,
   solid Gibbs energies `0` and liquid Gibbs energies equal to `ΔG_i(T)`, at `T = 3/2`, satisfy
   every hypothesis of (i), so an equilibrium pair in `(0, 1)²` exists; at `T = 3` the
   hypotheses of (ii) hold together.
-/

namespace Coelestis.PhaseTransformations.Test

open Real Set Filter Topology

/-- Test 1: the exact solidus at `k_A = 1/2`, `k_B = 2`. -/
example : lensSolidus (1 / 2) 2 = 2 / 3 := by norm_num [lensSolidus]

/-- Test 1: the exact liquidus at `k_A = 1/2`, `k_B = 2`. -/
example : (1 / 2 : ℝ) * lensSolidus (1 / 2) 2 = 1 / 3 := by norm_num [lensSolidus]

/-- Test 1: the pair `(2/3, 1/3)` satisfies the relations directly. -/
example : LensRelations (1 / 2) 2 (2 / 3) (1 / 3) := by norm_num [LensRelations]

/-- Test 1: and it is the unique solution given by `lensRelations_iff`. -/
example (xs xl : ℝ) (h : LensRelations (1 / 2) 2 xs xl) : xs = 2 / 3 ∧ xl = 1 / 3 := by
  obtain ⟨h1, h2⟩ := (lensRelations_iff (by norm_num) (by norm_num)).1 h
  refine ⟨?_, ?_⟩
  · rw [h1]; norm_num [lensSolidus]
  · rw [h2]; norm_num [lensSolidus]

/-- Test 2: fusion Gibbs energy. -/
example : fusionGibbs 1 2 1 = 1 / 2 := by norm_num [fusionGibbs]

/-- Test 2: partition ratio above the melting point. -/
example : partitionRatio 2 1 1 2 = Real.exp 1 := by norm_num [partitionRatio, fusionGibbs]

/-- Test 2: the ideal chemical potential of a pure phase. -/
example (G RT : ℝ) : idealChemPot G RT 1 = G := by simp [idealChemPot]

/-- Test 3: the hypotheses of (i) hold together and yield an equilibrium pair. -/
example : ∃ xs xl : ℝ, xs ∈ Ioo (0 : ℝ) 1 ∧ xl ∈ Ioo (0 : ℝ) 1 ∧
    IsLensEquilibrium 0 (fusionGibbs 1 2 (3 / 2)) 0 (fusionGibbs 1 1 (3 / 2)) (1 * (3 / 2))
      xs xl := by
  obtain ⟨p, hp, -⟩ := idealBinaryLens_existsUnique (R := 1) (T := 3 / 2) (TA := 2) (TB := 1)
    (ΔHA := 1) (ΔHB := 1) (GAs := 0) (GAl := fusionGibbs 1 2 (3 / 2)) (GBs := 0)
    (GBl := fusionGibbs 1 1 (3 / 2)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (sub_zero _) (sub_zero _) (by norm_num)
  exact ⟨p.1, p.2, hp⟩

/-- Test 3: the hypotheses of (ii) hold together at `T = 3 ≥ T_A = 2`. -/
example : ¬ ∃ xs xl : ℝ, xs ∈ Ioo (0 : ℝ) 1 ∧ xl ∈ Ioo (0 : ℝ) 1 ∧
    IsLensEquilibrium 0 (fusionGibbs 1 2 3) 0 (fusionGibbs 1 1 3) (1 * 3) xs xl :=
  idealBinaryLens_no_solution (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (sub_zero _) (sub_zero _) (Or.inl (by norm_num))

/-- Test 3: the limit hypotheses hold together for the same parameters. -/
example : Tendsto (solidusComposition 1 2 1 1 1) (𝓝[<] 2) (𝓝 1) :=
  (idealBinaryLens_tendsto_TA (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

end Coelestis.PhaseTransformations.Test
