import Coelestis.QuantumFieldTheory.WightmanSpectralTests

/-! QF-09 · A unit atom in the allowed region passes tests in the forbidden region. -/

open MeasureTheory Set Coelestis.QuantumFieldTheory

example : Measure.dirac (1 : ℝ) (Iio 0) = 0 := by
  refine wightman_smooth_tests_measure_zero (Measure.dirac (1 : ℝ)) (Iio 0)
    isOpen_Iio ?_
  intro f hf _ hs
  rw [integral_dirac' f 1 hf.continuous.measurable.stronglyMeasurable]
  by_contra h
  have hOne : (1 : ℝ) ∈ Function.support f := h
  have hlt : (1 : ℝ) < 0 := hs (subset_tsupport f hOne)
  norm_num at hlt
