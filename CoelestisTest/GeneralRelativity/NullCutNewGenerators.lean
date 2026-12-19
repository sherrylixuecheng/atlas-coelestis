import Coelestis.GeneralRelativity.NullCutNewGenerators

open Coelestis.GeneralRelativity


open MeasureTheory

/-- Two unit point masses have area two for unit density. -/
example : (∫ _ : ℕ, (1 : ℝ) ∂(Measure.dirac 0 + Measure.dirac 1)) = 2 := by
  rw [integral_add_measure (integrable_const _) (integrable_const _)]
  simp
  <;> norm_num
