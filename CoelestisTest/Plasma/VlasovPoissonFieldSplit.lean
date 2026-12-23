import Coelestis.Plasma.VlasovPoissonFieldSplit

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory

example : ‖∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()‖ ≤
    0 + (∫ _ : Unit, (1 : ℝ) ∂Measure.dirac ()) := by
  have h := vlasovPoisson_field_near_far (Measure.dirac ()) ∅ MeasurableSet.empty
    (fun _ => (1 : ℝ)) (fun _ => 1) 0 1 1 (by norm_num) (by norm_num)
    (by intro; norm_num) (by simp) (by intro; simp)
    (by simp) (by simp) (by simp) (by simp)
  simpa using h

/-- Three charges with counting measure: densities `ρ = (1, 2, 3)`, kernel `K = (4, 1/4, 1/9)`,
near zone `S = {0}`, `R = 2`, `ρ_max = 1`, `C = 2`. Far kernels satisfy `‖K‖ ≤ 1/R² = 1/4`. -/
private def rho3 : Fin 3 → ℝ := ![1, 2, 3]
private noncomputable def kernel3 : Fin 3 → ℝ := ![4, 1 / 4, 1 / 9]

example : ‖∫ x, rho3 x • kernel3 x ∂(Measure.count : Measure (Fin 3))‖ ≤
    1 * 2 * 2 + (∫ x, rho3 x ∂(Measure.count : Measure (Fin 3))) / 2 ^ 2 := by
  apply vlasovPoisson_field_near_far Measure.count {0} (measurableSet_singleton 0) kernel3 rho3
    2 2 1 (by norm_num) (by norm_num)
  · intro x
    fin_cases x <;> norm_num [rho3]
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    norm_num [rho3]
  · intro x hx
    fin_cases x
    · simp at hx
    · norm_num [kernel3]
    · norm_num [kernel3]
  · exact Integrable.of_finite
  · exact Integrable.of_finite.integrableOn
  · rw [integral_singleton]
    norm_num [kernel3]
  · exact Integrable.of_finite

/-- Known answers: the total field is `4 + 1/2 + 1/3 = 29/6`, below the bound
`1·2·2 + 6/4 = 11/2`. -/
example : (∫ x, rho3 x • kernel3 x ∂(Measure.count : Measure (Fin 3))) = 29 / 6 ∧
    (∫ x, rho3 x ∂(Measure.count : Measure (Fin 3))) = 6 := by
  simp only [integral_count, Fin.sum_univ_three, rho3, kernel3, smul_eq_mul]
  norm_num

end CoelestisTest.Plasma
