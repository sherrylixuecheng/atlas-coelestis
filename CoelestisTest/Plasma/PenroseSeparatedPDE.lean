import Coelestis.Plasma.PenroseSeparatedPDE

/-! PL-13 · The separated wave has unit normalization and a genuine growing time phase. -/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.Plasma

example (k : ℝ) (z : ℂ) : penrosePlaneWave k z 0 0 = 1 := by
  simp [penrosePlaneWave]

example : ‖penrosePlaneWave 1 Complex.I 1 0‖ = Real.exp 1 := by
  norm_num [penrosePlaneWave, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

example :
    ¬ (∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ t x v : ℝ,
        deriv (fun s => penrosePlaneWave 1 z s x * f v) t +
          (v : ℂ) * deriv (fun y => penrosePlaneWave 1 z t y * f v) x = 0) ∧
      (∀ t x : ℝ,
        -deriv (deriv (penrosePlaneWave 1 z t)) x =
          ∫ v, penrosePlaneWave 1 z t x * f v)) := by
  have hsgn : ∀ᵐ v : ℝ ∂volume, (0 : ℝ) * (v ^ 2 - 0 ^ 2) ≤ 0 := by simp
  have h := penrose_separated_pde_threshold (fun _ => 0) (integrable_zero _ _ _)
    (by intro v; rfl) 0 hsgn 1 one_pos
  simpa using mt h.mp (by simp : ¬ (1 : ℝ) ^ 2 < ∫ _ : ℝ, (0 : ℝ))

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

private lemma boxG_even : Function.Even boxG := fun v => by
  unfold boxG
  by_cases h : v ∈ Set.Icc (-1 : ℝ) 1
  · have h' : -v ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [h.2], by linarith [h.1]⟩
    rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
    rfl
  · have h' : -v ∉ Set.Icc (-1 : ℝ) 1 := fun hh => h ⟨by linarith [hh.2], by linarith [hh.1]⟩
    rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']

/-- PL-58: an unstable separated mode exists for the box quotient at `k = 1`. -/
example : ∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ t x v : ℝ,
        deriv (fun s => penrosePlaneWave 1 z s x * f v) t +
          (v : ℂ) * deriv (fun y => penrosePlaneWave 1 z t y * f v) x =
          deriv (penrosePlaneWave 1 z t) x * ((boxG v : ℂ) * (v : ℂ))) ∧
      (∀ t x : ℝ,
        -deriv (deriv (penrosePlaneWave 1 z t)) x =
          ∫ v, penrosePlaneWave 1 z t x * f v) :=
  (penrose_separated_pde_threshold boxG boxG_integrable boxG_even 1 boxG_sign 1 one_pos).mpr
    (by rw [boxG_integral]; norm_num)

end Coelestis.Plasma
