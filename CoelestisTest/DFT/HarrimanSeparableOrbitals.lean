import Coelestis.DFT.HarrimanSeparableOrbitals

/-! # Normalized one-orbital tensor product on two unit-mass spaces. -/
namespace CoelestisTest.DFT

open Coelestis.DFT MeasureTheory

local instance : MeasurableSpace Unit := ⊤

example : (∫ _ : Unit × Unit, (1 : ℂ) ∂((Measure.dirac ()).prod (Measure.dirac ()))) = 1 := by
  have h := harriman_separable_lift (μ := Measure.dirac ()) (ν := Measure.dirac ())
    (fun _ _ : Unit ↦ (1 : ℂ)) (fun _ ↦ 1) (by intro i j; cases i; cases j; simp) (by simp)
  simpa using h.1 () ()

/-- Two orthonormal site orbitals on `Fin 2` (counting measure) times the normalized second
factor `g = (3/5, 4/5)`. Known answer: the summed density at `(x, y) = (0, 1)` is
`(1 + 0) · (4/5)² = 16/25`. -/
example :
    let u : Fin 2 → Fin 2 → ℂ := fun i x ↦ if i = x then 1 else 0
    let g : Fin 2 → ℂ := ![3 / 5, 4 / 5]
    (∑ i, ‖u i 0 * g 1‖ ^ 2) = 16 / 25 := by
  intro u g
  have hU : ∀ i j, (∫ x, star (u i x) * u j x ∂(Measure.count : Measure (Fin 2))) =
      if i = j then 1 else 0 := by
    intro i j
    rw [integral_count]
    fin_cases i <;> fin_cases j <;> simp [u, Fin.sum_univ_two]
  have hG : (∫ y, star (g y) * g y ∂(Measure.count : Measure (Fin 2))) = 1 := by
    rw [integral_count]
    simp only [g, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    apply Complex.ext <;> simp <;> norm_num
  have h := (harriman_separable_lift (μ := Measure.count) (ν := Measure.count) u g hU hG).2 0 1
  rw [h]
  simp [u, g, Fin.sum_univ_two]
  norm_num

end CoelestisTest.DFT
