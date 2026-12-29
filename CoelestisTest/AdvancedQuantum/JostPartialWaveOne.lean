import Coelestis.AdvancedQuantum.JostPartialWaveOne

/-!
# Tests for `JostPartialWaveOne` (`jostFunction1_threshold`)

1. Witness: the free potential `V = 0` on `[0, 1]` satisfies the standing hypotheses (continuous
   and real).
2. Known answer: for `V = 0` at `k = 0` the reduced regular solution is `w ≡ 1` on `[0, 1]`
   (by the uniqueness theorem `regularSolution1_reduced_unique`), so `φ₁ = r²`.
3. Known answer: the free Jost function at threshold is `F₁(0) = -1` (the normalisation), so the
   free problem has no threshold zero; `jostFunction1_threshold` then reports `φ₁(0,1) + φ₁'(0,1) ≠ 0` (here `3`).
-/

set_option autoImplicit false

open Set Complex Filter Topology

namespace Coelestis.AdvancedQuantum.JostPartialWaveOneTest

open Coelestis.AdvancedQuantum

/-- The free potential satisfies the hypotheses of the module. -/
lemma free_hypotheses : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc 0 1) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, ((fun _ : ℝ => (0 : ℂ)) r).im = 0 :=
  ⟨continuousOn_const, fun _ _ => rfl⟩

/-- For `V = 0` and `k = 0` the reduced regular solution is identically `1` on `[0, 1]`. -/
lemma free_reduced (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    pw1Reduced (clampedPotential 1 (fun _ => 0)) ((0 : ℂ) ^ 2) r = 1 :=
  (regularSolution1_reduced_unique 1 (fun _ => 0) zero_le_one continuousOn_const 0
    (fun _ => 1) continuousOn_const (fun r _ => by simp) r hr).symm

lemma free_reducedDeriv : pw1ReducedDeriv (clampedPotential 1 (fun _ => 0)) ((0 : ℂ) ^ 2) 1 = 0 := by
  simp [pw1ReducedDeriv, clampedPotential]

/-- The free regular solution at zero energy is `r²`. -/
example (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : regularSolution1 1 (fun _ => 0) 0 r = (r : ℂ) ^ 2 := by
  rw [regularSolution1, free_reduced r hr, mul_one]

/-- The free Jost function at threshold equals `-1`. -/
lemma free_jost_zero : jostFunction1 1 (fun _ => 0) 0 = -1 := by
  have h1 := free_reduced 1 ⟨zero_le_one, le_rfl⟩
  unfold jostFunction1 regularSolution1 regularSolution1Deriv
  rw [h1, free_reducedDeriv]
  simp only [exteriorSolution1, exteriorSolution1Deriv, mul_zero, zero_mul, Complex.exp_zero,
    ofReal_one]
  field_simp
  ring

/-- Consistency with `jostFunction1_threshold`: the free problem has no threshold zero. -/
example : regularSolution1 1 (fun _ => 0) 0 1 + (1 : ℝ) * regularSolution1Deriv 1 (fun _ => 0) 0 1 ≠ 0 := by
  intro h
  have hiff := (jostFunction1_threshold 1 (fun _ => 0) one_pos free_hypotheses.1
    free_hypotheses.2).2.1
  have := hiff.mpr h
  rw [free_jost_zero] at this
  norm_num at this

end Coelestis.AdvancedQuantum.JostPartialWaveOneTest
