import Coelestis.Plasma.PenroseSingleSignChange

/-! The zero profile has no growing root at positive wave number. -/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Filter

example : ¬ ∃ z : ℂ, 0 < z.im ∧ penroseSymmetricResponse (fun _ => 0) z = 1 := by
  have h := penrose_single_sign_change_criterion (fun _ => 0) (by simp) 1
    (Eventually.of_forall (by intro v; simp)) 1 zero_lt_one
  intro hRoot
  have hImpossible := h.mp (by simpa only [Complex.ofReal_one, one_pow] using hRoot)
  norm_num at hImpossible

example (s : ℝ) (hs : 0 < s) :
    penroseSymmetricResponse (fun _ => 0) (Complex.I * (s : ℂ)) = 0 := by
  rw [penrose_symmetric_response_on_axis _ _ hs]
  simp [penroseImaginaryResponse]

/-! A growing mode: the box quotient `g = 1_{[-1,1]}` is even, integrable, changes sign
across `c = 1` in the required sense, and `∫ g = 2 > 1 = k²` at `k = 1`. -/

private noncomputable def boxG : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator 1

private lemma boxG_integrable : Integrable boxG :=
  (continuous_one.integrableOn_Icc).integrable_indicator measurableSet_Icc

private lemma boxG_integral : ∫ v, boxG v = 2 := by
  rw [boxG, integral_indicator_one measurableSet_Icc, Real.volume_real_Icc]
  norm_num

private lemma boxG_sign : ∀ᵐ v : ℝ ∂volume, boxG v * (v ^ 2 - 1 ^ 2) ≤ 0 :=
  Filter.Eventually.of_forall fun v => by
    by_cases h : v ∈ Set.Icc (-1 : ℝ) 1
    · rw [boxG, Set.indicator_of_mem h, Pi.one_apply, one_mul]
      nlinarith [h.1, h.2]
    · rw [boxG, Set.indicator_of_notMem h]
      simp

/-- PL-59: the criterion produces a growing root for the box quotient. -/
example : ∃ z : ℂ, 0 < z.im ∧ penroseSymmetricResponse boxG z = ((1 : ℝ) : ℂ) ^ 2 :=
  (penrose_single_sign_change_criterion boxG boxG_integrable 1 boxG_sign 1 one_pos).mpr
    (by rw [boxG_integral]; norm_num)

/-- Above the threshold `k² = 4 > 2` there is no growing root. -/
example : ¬ ∃ z : ℂ, 0 < z.im ∧ penroseSymmetricResponse boxG z = ((2 : ℝ) : ℂ) ^ 2 := fun h => by
  have := (penrose_single_sign_change_criterion boxG boxG_integrable 1 boxG_sign 2
    two_pos).mp h
  rw [boxG_integral] at this
  norm_num at this

end CoelestisTest.Plasma
