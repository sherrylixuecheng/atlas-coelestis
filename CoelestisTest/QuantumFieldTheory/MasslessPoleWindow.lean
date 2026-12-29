import Coelestis.QuantumFieldTheory.MasslessPoleWindow

/-!
# QF-243 · Finite-momentum checks for the massless-pole bounds

One spectrum has a massless atom, a positive atom inside the low window,
and an atom in the tail. In the gapped example the first positive atom is
at the gap edge, where the rational error bound is attained.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace Coelestis.QuantumFieldTheory.MasslessPoleWindowTest

private noncomputable abbrev windowSpectrum : Measure ℝ≥0 :=
  Measure.dirac 0 + (Measure.dirac 1 + Measure.dirac 4)

private noncomputable abbrev gapSpectrum : Measure ℝ≥0 := Measure.dirac 0 + Measure.dirac 4

private theorem integral_two_atoms (F : ℝ≥0 → ℝ) (a b : ℝ≥0) :
    ∫ s, F s ∂(Measure.dirac a + Measure.dirac b) = F a + F b := by
  rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]

private theorem window_zero_mass : windowSpectrum.real {0} = 1 := by
  norm_num [Measure.real, add_apply]

private theorem window_core_mass : windowSpectrum.real (Ioo 0 2) = 1 := by
  norm_num [Measure.real, add_apply]

private theorem window_tail_mass : windowSpectrum.real (Ici 2) = 1 := by
  norm_num [Measure.real, add_apply]

example :
    (1 / 3 : ℝ) ≤ (∫ s : ℝ≥0, (1 + (s : ℝ))⁻¹ ∂windowSpectrum) - 1 ∧
      (∫ s : ℝ≥0, (1 + (s : ℝ))⁻¹ ∂windowSpectrum) - 1 ≤ 4 / 3 := by
  have h := massless_pole_window_error windowSpectrum 1 one_pos 2 (by norm_num)
  dsimp only at h
  rw [window_zero_mass, window_core_mass, window_tail_mass] at h
  norm_num at h
  exact ⟨h.1, by linarith only [h.2]⟩

example : (∫ s : ℝ≥0, (1 + (s : ℝ))⁻¹ ∂windowSpectrum) - 1 = 7 / 10 := by
  rw [integral_add_measure (integrable_dirac (by simp))
    ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))),
    integral_dirac, integral_two_atoms]
  norm_num

private theorem gap_zero_mass : gapSpectrum.real {0} = 1 := by
  norm_num [Measure.real, add_apply]

private theorem gap_tail_mass : gapSpectrum.real (Ici 4) = 1 := by
  norm_num [Measure.real, add_apply]

example :
    let error := 2 * (∫ s : ℝ≥0, (2 + (s : ℝ))⁻¹ ∂gapSpectrum) - 1
    (0 ≤ error ∧ error ≤ 1 / 3) ∧ error = 1 / 3 := by
  have hGap : gapSpectrum (Ioo 0 4) = 0 := by norm_num [add_apply]
  have h := massless_pole_error_of_gap gapSpectrum 2 (by norm_num) 4 (by norm_num) hGap
  dsimp only at h ⊢
  rw [gap_zero_mass, gap_tail_mass] at h
  norm_num at h
  refine ⟨⟨sub_nonneg.mpr h.1, by linarith only [h.2.1]⟩, ?_⟩
  rw [integral_two_atoms]
  norm_num

end Coelestis.QuantumFieldTheory.MasslessPoleWindowTest
