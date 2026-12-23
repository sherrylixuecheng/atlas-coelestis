import Coelestis.Environmental.FugacityPartitioning

/-!
# Tests for EG-06 · Henry's law and Mackay fugacity models

1. **The hypotheses can hold together** (the statements are not vacuous): a two-compartment
   air-water level III model with transfers both ways (`T 0 1 = T 1 0 = 1`) and loss only from air
   (`L = (1, 0)`) meets the non-negativity and reachability hypotheses (water reaches air in one
   transfer); `R T = 2`, `K_H = 4` meet the Henry hypotheses with an ideal-gas `p`.
2. **Known answers**:
   * Henry: `R T = 2`, `K_H = 4`, `c_w = 1`: Henry's law gives `p = 4`, so `c_a = p / (R T) = 2` and
     `K_AW = K_H / (R T) = 2`.
   * Level I: `V = (1, 2)`, `Z = (1, 1)`, `M = 6`: `f = 6 / 3 = 2`.
   * Level II: `E = (1, 3)`, `D = (1, 1)`: `f = 4 / 2 = 2`.
   * Level III with emissions `E = (1, 1)`: the balances `1 + f₁ = 2 f₀` and `1 + f₀ = f₁` give
     `f = (2, 3)`, the unique solution; total emission `2` equals the loss `L₀ f₀ = 2`.
-/

namespace Coelestis.Environmental.Test

open Matrix

/-- Test 1/2a (Henry): `R T = 2`, `K_H = 4`, `c_a = 2`, `c_w = 1`, `p = 4` are in air-water
equilibrium, and `K_AW = 2`. -/
example : (2 : ℝ) / zAir 2 1 = 1 / zWater 4 ∧ zAir 2 1 / zWater 4 = 2 := by
  obtain ⟨_, hEq, _, hK⟩ := henry_air_water (R := 2) (T := 1) (KH := 4) (p := 4) (ca := 2) (cw := 1)
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hEq.2 (by norm_num), by rw [hK]; norm_num⟩

/-- Test 2b (level I): `V = (1, 2)`, `Z = (1, 1)`, `M = 6` gives `f = 2`. -/
example : ∑ i : Fin 2, (2 : ℝ) * ![1, 2] i * ![1, 1] i = 6 := by
  rw [(mackay_levelI (V := ![1, 2]) (Z := ![1, 1]) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) 6).1]
  simp [Fin.sum_univ_two]; norm_num

/-- Test 2c (level II): `E = (1, 3)`, `D = (1, 1)` gives `f = 2`. -/
example : (∑ i : Fin 2, ![(1 : ℝ), 3] i) / ∑ i : Fin 2, ![(1 : ℝ), 1] i = 2 := by
  simp [Fin.sum_univ_two]; norm_num

example (f : ℝ) (hf : ∑ i : Fin 2, ![(1 : ℝ), 3] i = ∑ i : Fin 2, ![(1 : ℝ), 1] i * f) : f = 2 := by
  rw [(mackay_levelII (E := ![1, 3]) (D := ![1, 1]) (by simp [Fin.sum_univ_two])).1 f]
    at hf
  rw [hf]; simp [Fin.sum_univ_two]; norm_num

/-- Two-compartment air (0) / water (1) model: transfers both ways, loss only from air. -/
private def Tw : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
private def Lw : Fin 2 → ℝ := ![1, 0]
private def Ew : Fin 2 → ℝ := ![1, 1]

private theorem Tw_nonneg : ∀ i j, 0 ≤ Tw i j := by
  intro i j; fin_cases i <;> fin_cases j <;> simp [Tw]

private theorem Lw_nonneg : ∀ i, 0 ≤ Lw i := by intro i; fin_cases i <;> simp [Lw]

/-- Test 1 (level III): every compartment reaches the lossy air compartment. -/
private theorem Tw_out :
    ∀ i, ∃ r, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Tw a b) i r ∧ 0 < Lw r := by
  intro i
  refine ⟨0, ?_, by simp [Lw]⟩
  fin_cases i
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨by decide, by simp [Tw]⟩

/-- Test 2d (level III): `f = (2, 3)` solves the balance. -/
private theorem balance_23 : LevelIIIBalance Tw Lw Ew ![2, 3] := by
  intro i; fin_cases i <;> simp [Tw, Lw, Ew, Fin.sum_univ_two] <;> norm_num

/-- Test 2d: the unique steady state is `f = (2, 3)`. -/
example (f : Fin 2 → ℝ) (hf : LevelIIIBalance Tw Lw Ew f) : f = ![2, 3] :=
  (mackay_levelIII_existsUnique Ew Tw_nonneg Lw_nonneg Tw_out).unique hf balance_23

/-- Test 2d: the solution is non-negative and total emission `2` equals total loss. -/
example : (∀ i, 0 ≤ (![2, 3] : Fin 2 → ℝ) i) ∧ ∑ i, Ew i = ∑ i, Lw i * (![2, 3] : Fin 2 → ℝ) i :=
  ⟨mackay_levelIII_nonneg Tw_nonneg Lw_nonneg Tw_out (by intro i; fin_cases i <;> simp [Ew])
    balance_23, mackay_levelIII_massBalance balance_23⟩

/-- Test 1 (level III, existence for any emissions): the hypotheses are jointly satisfiable. -/
example (E : Fin 2 → ℝ) : ∃ f, LevelIIIBalance Tw Lw E f :=
  (mackay_levelIII_existsUnique E Tw_nonneg Lw_nonneg Tw_out).exists

end Coelestis.Environmental.Test
