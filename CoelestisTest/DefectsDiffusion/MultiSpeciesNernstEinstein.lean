import Coelestis.DefectsDiffusion.MultiSpeciesNernstEinstein

/-!
# Tests for the multi-species Nernst–Einstein relation (DD-01 extension)

1. **The hypotheses can hold together**: a 1:1 salt (`Fin 2`, charges `q = (1, −1)`, unit
   concentrations, `D = (2, 3)`, `B = D`) at `k = T = 1` satisfies both Einstein relations, so
   the total current in the field `E` is `σ E`; with `N_A = e = 1` the molar hypotheses hold too.
2. **Known answer**: `σ = 1·1²·2/1 + 1·(−1)²·3/1 = 5` for that salt.
3. **Known answer, molar form**: `F = 2`, `R = T = 1`, `z = (1, −1)`, `c = (1, 1)`,
   `D = (2, 3)` give `σ = (4/1)(2 + 3) = 20`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-- Test 1: the per-species Einstein relations hold together and the theorem applies. -/
example (E x : ℝ) :
    totalNernstPlanckCurrent (fun _ : Fin 2 => (1 : ℝ)) ![1, -1] ![2, 3] ![2, 3] E x =
      multiSpeciesConductivity (fun _ : Fin 2 => (1 : ℝ)) ![1, -1] ![2, 3] 1 1 * E :=
  totalCurrent_eq_conductivity_mul one_pos one_pos (fun i => by fin_cases i <;> simp) E x

/-- Test 1 (molar form): `N_A = e = 1`, `F = R = 1` are consistent with all hypotheses. -/
example (E x : ℝ) :
    totalNernstPlanckCurrent (fun _ : Fin 2 => (1 : ℝ)) ![1, -1] ![2, 3] ![2, 3] E x =
      molarConductivity 1 1 1 ![1, -1] (fun _ : Fin 2 => (1 : ℝ)) ![2, 3] * E :=
  totalCurrent_eq_molarConductivity_mul (NA := 1) (e := 1) one_pos one_pos one_pos
    (fun i => by fin_cases i <;> simp) (fun _ => by simp)
    (fun i => by fin_cases i <;> simp) (by norm_num) (by norm_num) E x

/-- Test 2: known conductivity of the 1:1 salt. -/
example : multiSpeciesConductivity (fun _ : Fin 2 => (1 : ℝ)) ![1, -1] ![2, 3] 1 1 = 5 := by
  norm_num [multiSpeciesConductivity, nernstEinsteinConductivity, Fin.sum_univ_two]

/-- Test 3: known molar conductivity. -/
example : molarConductivity 2 1 1 ![1, -1] (fun _ : Fin 2 => (1 : ℝ)) ![2, 3] = 20 := by
  norm_num [molarConductivity, Fin.sum_univ_two]

end Coelestis.DefectsDiffusion.Test
