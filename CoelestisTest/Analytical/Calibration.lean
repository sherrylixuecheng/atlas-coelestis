import Coelestis.Analytical.Calibration

/-!
# Tests for AN-08 · Linear calibration, standard addition and detection limit

1. **The hypotheses can hold together** (the statements are not vacuous): three standards
   `x = (0, 1, 2)` are not all equal; a unit-variance blank has `σ₀ = 1 > 0`; and a quantile
   `z` with `Φ(z) = 1 − 0.05` exists, so the Currie hypotheses are satisfiable.
2. **Known answer from the definitions**: for `x = (0, 1, 2)`, `y = (1, 2, 6)` the means are `1`
   and `3`, `S_xx = 2`, `S_xy = 5`, so `b̂ = 5/2` and `â = 1/2`, computed by unfolding the
   definitions, not from the theorems.
3. **Known answers from the theorems**: exact data `y = 1 + 2x` give back `â = 1`, `b̂ = 2`;
   inverse prediction of `y₀ = 7` on `y = 1 + 2x` is `3`; standard addition with sensitivity
   `k = 2`, unknown `cₓ = 3` and additions `0, 1, 2` gives ratio `3` and x-intercept `−3`;
   `L_D = 2 z σ₀` for equal risks.
-/

namespace Coelestis.Analytical.Test

open Coelestis.Analytical Finset
open scoped NNReal

/-- Test 1a: standards that are not all equal. -/
example : ∃ i j, (![0, 1, 2] : Fin 3 → ℝ) i ≠ ![0, 1, 2] j := ⟨0, 1, by simp⟩

/-- Test 1b: the Currie hypotheses `σ₀ > 0` and `Φ(z) = 1 − α` hold together for `α = 0.05`. -/
example : ∃ (σ₀ : ℝ≥0) (z : ℝ), 0 < σ₀ ∧ stdNormalCDF z = 1 - 0.05 := by
  obtain ⟨z, hz, -⟩ := existsUnique_stdNormalCDF_eq (p := 1 - 0.05) (by norm_num) (by norm_num)
  exact ⟨1, z, one_pos, hz⟩

/-- Test 2: least-squares slope `5/2` and intercept `1/2` straight from the definitions. -/
example : lsSlope (![0, 1, 2] : Fin 3 → ℝ) ![1, 2, 6] = 5 / 2 ∧
    lsIntercept (![0, 1, 2] : Fin 3 → ℝ) ![1, 2, 6] = 1 / 2 := by
  have hx : calMean (![0, 1, 2] : Fin 3 → ℝ) = 1 := by
    simp [calMean, Fin.sum_univ_succ]; norm_num
  have hy : calMean (![1, 2, 6] : Fin 3 → ℝ) = 3 := by
    simp [calMean, Fin.sum_univ_succ]; norm_num
  have hs : lsSlope (![0, 1, 2] : Fin 3 → ℝ) ![1, 2, 6] = 5 / 2 := by
    simp only [lsSlope, calSxy, calSxx, hx, hy, Fin.sum_univ_succ]
    simp; norm_num
  refine ⟨hs, ?_⟩
  rw [lsIntercept, hs, hx, hy]; norm_num

/-- Test 3a: exact data `y = 1 + 2x` give back intercept `1` and slope `2`. -/
example : lsIntercept (![0, 1, 2] : Fin 3 → ℝ) (fun i => 1 + 2 * ![0, 1, 2] i) = 1 ∧
    lsSlope (![0, 1, 2] : Fin 3 → ℝ) (fun i => 1 + 2 * ![0, 1, 2] i) = 2 :=
  ⟨lsIntercept_exact ⟨0, 1, by simp⟩ 1 2, lsSlope_exact ⟨0, 1, by simp⟩ 1 2⟩

/-- Test 3b: inverse prediction of `y₀ = 7` on the line `y = 1 + 2x`. -/
example : inversePrediction 1 2 7 = 3 := by norm_num [inversePrediction]

/-- Test 3c: standard addition with `k = 2`, `cₓ = 3`, additions `0, 1, 2`. -/
example : lsIntercept (![0, 1, 2] : Fin 3 → ℝ) (fun i => 2 * (3 + ![0, 1, 2] i)) /
      lsSlope (![0, 1, 2] : Fin 3 → ℝ) (fun i => 2 * (3 + ![0, 1, 2] i)) = 3 ∧
    inversePrediction (lsIntercept (![0, 1, 2] : Fin 3 → ℝ) (fun i => 2 * (3 + ![0, 1, 2] i)))
      (lsSlope (![0, 1, 2] : Fin 3 → ℝ) (fun i => 2 * (3 + ![0, 1, 2] i))) 0 = -3 :=
  ⟨standardAddition_ratio ⟨0, 1, by simp⟩ two_ne_zero 3,
    standardAddition_xIntercept ⟨0, 1, by simp⟩ two_ne_zero 3⟩

/-- Test 3d: equal risks and constant σ, `L_D = 2 z σ₀`; with `z = 1.645` this is `3.29 σ₀`
(the value of `z₀.₉₅` itself is not formalized). -/
example (σ₀ : ℝ) : detectionLimit (criticalLevel 1.645 σ₀) 1.645 σ₀ = 3.29 * σ₀ := by
  rw [detectionLimit_const_sigma]; norm_num

section Propagation

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Test 4a (AN-08.26, known answer): for one square-integrable input, `Var[3 + 2 X] = 4 Var X`. -/
example (X : Ω → ℝ) (hX : MemLp X 2 P) : Var[fun ω => 3 + 2 * X ω; P] = 4 * Var[X; P] := by
  have h := variance_affine_response (P := P) (X := fun _ : Fin 1 => X) (fun _ => hX) 3
    (fun _ => 2)
  simp only [Fin.sum_univ_one] at h
  rw [h, covariance_self hX.aestronglyMeasurable.aemeasurable]
  ring

/-- Test 4b (AN-08.28, AN-08.29): the hypotheses hold together, with constant inputs at the
non-zero centres `2` and `3`, which are independent and bounded with `R = 0`. -/
example :
    Tendsto (fun ε : ℝ =>
        Var[fun _ : Ω => (2 + ε * ((2 : ℝ) - 2)) * (3 + ε * ((3 : ℝ) - 3)); P] / ε ^ 2) (𝓝[≠] 0)
      (𝓝 ((2 * 3) ^ 2 * (Var[fun _ : Ω => (2 : ℝ); P] / 2 ^ 2 +
        Var[fun _ : Ω => (3 : ℝ); P] / 3 ^ 2))) ∧
    Tendsto (fun ε : ℝ =>
        Var[fun _ : Ω => (2 + ε * ((2 : ℝ) - 2)) / (3 + ε * ((3 : ℝ) - 3)); P] / ε ^ 2) (𝓝[≠] 0)
      (𝓝 ((2 / 3) ^ 2 * (Var[fun _ : Ω => (2 : ℝ); P] / 2 ^ 2 +
        Var[fun _ : Ω => (3 : ℝ); P] / 3 ^ 2))) :=
  ⟨tendsto_variance_product (R := 0) aemeasurable_const aemeasurable_const
      (indepFun_const_left _ _) (Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ => by simp) two_ne_zero three_ne_zero,
    tendsto_variance_quotient (R := 0) aemeasurable_const aemeasurable_const
      (indepFun_const_left _ _) (Eventually.of_forall fun _ => by simp)
      (Eventually.of_forall fun _ => by simp) two_ne_zero three_ne_zero⟩

end Propagation

end Coelestis.Analytical.Test
