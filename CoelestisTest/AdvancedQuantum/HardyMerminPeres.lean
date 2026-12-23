import Coelestis.AdvancedQuantum.HardyMerminPeres

/-!
# Tests for QA-20 · Mermin–Peres magic square and Hardy's paradox

1. **Known answers (Mermin–Peres):** `Y ⊗ Y` squares to `I`; the third column multiplies to `−I`;
   the first row multiplies to `+I`. The no-go covers the `±1` case.
2. **Hypotheses can hold together (Hardy):** the state `(3/5)|00⟩ + (4/5)|11⟩` is normalized,
   entangled and not maximally entangled, so `hardy_nonlocality` applies to it.
3. **Known answers (Hardy):** the Born rule gives probability 1 for `|00⟩` and the projectors onto
   `|0⟩`; Hardy's maximum `(5√5 − 11)/2` lies in `(0.09, 0.091)`; Hardy's conditions are
   satisfiable by quantum probabilities (`hardy_prob_max_attained`).
4. **The local model is not vacuous:** a one-point hidden-variable space with all outcomes 1 gives
   `P(a = 1, b = 1) = 1`, and a model with all outcomes 0 satisfies the three Hardy zero conditions.
-/

namespace Coelestis.AdvancedQuantum.HardyMerminPeresTest

open Coelestis.AdvancedQuantum Matrix Complex MeasureTheory
open scoped Kronecker

/-- Test 1: `(Y ⊗ Y)² = I`. -/
example : merminPeresSquare 2 2 * merminPeresSquare 2 2 = 1 :=
  (merminPeresSquare_observable 2 2).2

/-- Test 1: the third column multiplies to `−I`. -/
example : merminPeresSquare 0 2 * merminPeresSquare 1 2 * merminPeresSquare 2 2 =
    -(1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  rw [merminPeresSquare_products.2 2]
  simp [merminPeresColumnSign]

/-- Test 1: the first row multiplies to `+I`. -/
example : merminPeresSquare 0 0 * merminPeresSquare 0 1 * merminPeresSquare 0 2 = 1 :=
  merminPeresSquare_products.1 0

/-- Test 1: in particular no `±1` assignment respects the six product rules. -/
example : ¬ ∃ v : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ → ℝ,
    (∀ i j, v (merminPeresSquare i j) = 1 ∨ v (merminPeresSquare i j) = -1) ∧
      IsMerminPeresValueAssignment v :=
  fun ⟨v, _, hv⟩ => merminPeres_no_value_assignment ⟨v, hv⟩

/-- The state `(3/5)|00⟩ + (4/5)|11⟩`. -/
private noncomputable def testState : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, 0; 0, 4 / 5]

/-- Test 2: normalized. -/
private lemma testState_normalized : IsNormalizedTwoQubit testState := by
  simp [IsNormalizedTwoQubit, testState, Fin.sum_univ_two, normSq_apply]
  norm_num

/-- Test 2: entangled. -/
private lemma testState_entangled : ¬ IsProductTwoQubit testState := by
  rintro ⟨a, b, h⟩
  have h00 := h 0 0; have h01 := h 0 1; have h10 := h 1 0; have h11 := h 1 1
  simp [testState] at h00 h01 h10 h11
  rcases h01 with h | h
  · rw [h, zero_mul] at h00; norm_num at h00
  · rw [h, mul_zero] at h11; norm_num at h11

/-- Test 2: not maximally entangled (the reduced state is `diag(9/25, 16/25)`). -/
private lemma testState_not_max : ¬ IsMaximallyEntangledTwoQubit testState := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [testState, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] at h00
  norm_num at h00

/-- Test 2: Hardy's theorem applies to `(3/5)|00⟩ + (4/5)|11⟩`. -/
example : ∃ PA PB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
    HardyConditions (hardyQuantumProb testState PA PB) := by
  obtain ⟨PA, PB, -, -, h, -⟩ :=
    hardy_nonlocality testState testState_normalized testState_entangled testState_not_max
  exact ⟨PA, PB, h⟩

/-- Test 3: Born rule, `|00⟩` measured by the projectors onto `|0⟩` gives probability 1. -/
example : hardyBornProb !![1, 0; 0, 0] (qubitProj ![1, 0]) (qubitProj ![1, 0]) = 1 := by
  rw [hardyBornProb_qubitProj]
  simp [hardyAmp, Fin.sum_univ_two]

/-- Test 3: Hardy's maximum `(5√5 − 11)/2 ≈ 0.0902`. -/
example : 0.09 < (5 * Real.sqrt 5 - 11) / 2 ∧ (5 * Real.sqrt 5 - 11) / 2 < 0.091 := by
  have h1 : (2.236 : ℝ) < Real.sqrt 5 := by
    rw [show (2.236 : ℝ) = Real.sqrt (2.236 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : Real.sqrt 5 < 2.2362 := by
    rw [show (2.2362 : ℝ) = Real.sqrt (2.2362 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor <;> linarith

/-- Test 3: Hardy's conditions are satisfiable by quantum probabilities. -/
example : ∃ (C : Matrix (Fin 2) (Fin 2) ℂ) (PA PB : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
    HardyConditions (hardyQuantumProb C PA PB) := by
  obtain ⟨C, PA, PB, -, -, -, h, -⟩ := hardy_prob_max_attained
  exact ⟨C, PA, PB, h⟩

/-- Test 4: a deterministic model with all outcomes 1 gives `P(1, 1) = 1`. -/
example : lhvProb (Measure.dirac ()) (fun _ _ => true) (fun _ _ => true) 1 1 true true = 1 := by
  simp [lhvProb]

/-- Test 4: a deterministic model with all outcomes 0 satisfies the three zero conditions. -/
example : lhvProb (Measure.dirac ()) (fun _ _ => false) (fun _ _ => false) 0 0 true true = 0 ∧
    lhvProb (Measure.dirac ()) (fun _ _ => false) (fun _ _ => false) 1 0 true false = 0 ∧
    lhvProb (Measure.dirac ()) (fun _ _ => false) (fun _ _ => false) 0 1 false true = 0 := by
  simp [lhvProb]

end Coelestis.AdvancedQuantum.HardyMerminPeresTest
