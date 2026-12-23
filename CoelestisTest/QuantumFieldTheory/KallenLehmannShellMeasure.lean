import Coelestis.QuantumFieldTheory.KallenLehmannShellMeasure

/-! QF-20 · point masses on the mass-square and momentum axes, with the
energy `f (E, p) = E` as test function. -/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

/-- The shell map `(m², p) ↦ (√(m² + |p|²), p)`. -/
private noncomputable abbrev klShell : ℝ × (Fin 3 → ℝ) → ℝ × (Fin 3 → ℝ) := fun z =>
  (Real.sqrt (z.1 + ∑ j, (z.2 j) ^ 2), z.2)

/-- Witness and known answer: mass `4` at momentum `(3, 0, 0)` has energy `5`. -/
example :
    (∫ z, ((z.1 : ℝ) : ℂ) ∂(Measure.map klShell
      ((Measure.dirac (16 : ℝ)).prod (Measure.dirac (![3, 0, 0] : Fin 3 → ℝ))))) = 5 := by
  have hsum : ∑ j : Fin 3, ((![3, 0, 0] : Fin 3 → ℝ) j) ^ 2 = 9 := by
    norm_num [Fin.sum_univ_three]
  have h5 : Real.sqrt (16 + 9) = 5 := by
    rw [show (16 : ℝ) + 9 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine (kallen_lehmann_shell_pairing (Measure.dirac (16 : ℝ))
    (Measure.dirac (![3, 0, 0] : Fin 3 → ℝ)) (fun z => ((z.1 : ℝ) : ℂ))
    (Continuous.aestronglyMeasurable (Complex.continuous_ofReal.comp continuous_fst))
    (by
      rw [Measure.dirac_prod_dirac]
      exact integrable_dirac eNorm_lt_top)).trans ?_
  rw [integral_dirac, integral_dirac]
  show ((Real.sqrt (16 + ∑ j : Fin 3, ((![3, 0, 0] : Fin 3 → ℝ) j) ^ 2) : ℝ) : ℂ) = 5
  simp only [hsum, h5]
  norm_num

/-- Known answer: a particle of mass `2` at rest has energy `2`. -/
example :
    (∫ z, ((z.1 : ℝ) : ℂ) ∂(Measure.map klShell
      ((Measure.dirac (4 : ℝ)).prod (Measure.dirac (0 : Fin 3 → ℝ))))) = 2 := by
  have h2 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  refine (kallen_lehmann_shell_pairing (Measure.dirac (4 : ℝ))
    (Measure.dirac (0 : Fin 3 → ℝ)) (fun z => ((z.1 : ℝ) : ℂ))
    (Continuous.aestronglyMeasurable (Complex.continuous_ofReal.comp continuous_fst))
    (by
      rw [Measure.dirac_prod_dirac]
      exact integrable_dirac eNorm_lt_top)).trans ?_
  rw [integral_dirac, integral_dirac]
  show ((Real.sqrt (4 + ∑ j : Fin 3, ((0 : Fin 3 → ℝ) j) ^ 2) : ℝ) : ℂ) = 2
  simp [h2]

end CoelestisTest.QuantumFieldTheory
