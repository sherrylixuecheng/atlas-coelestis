import CoelestisStatements.SoftMatter.MaierSaupeTransitionParent

/-! Orientation law with an independent two-point orientation coordinate.
The lifted ordered state still gives a nonzero equilibrium jump. -/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.SoftMatter

private noncomputable def fibreMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

private noncomputable def exampleLaw : Measure (ℝ × ℝ) :=
  maierSaupeAngularMeasure.prod fibreMeasure

private theorem fibreMeasure_univ : fibreMeasure univ = 1 := by
  have hDir (x : ℝ) : Measure.dirac x univ = 1 := by simp
  rw [fibreMeasure, smul_apply, add_apply, hDir, hDir, smul_eq_mul, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top

local instance fibreMeasure_probability : IsProbabilityMeasure fibreMeasure := ⟨fibreMeasure_univ⟩

private theorem exampleLaw_cosine : Measure.map Prod.fst exampleLaw = maierSaupeAngularMeasure := by
  rw [exampleLaw, Measure.map_fst_prod, fibreMeasure_univ, one_smul]

example : ∃ b δ : ℝ, 1 / 10 < b ∧ 0 < δ ∧
    IsMaierSaupeOrientationMinimizer exampleLaw Prod.fst b (fun _ => 1) ∧
    (∃ f, IsMaierSaupeOrientationMinimizer exampleLaw Prod.fst b f ∧
      maierSaupeOrientationMoment exampleLaw Prod.fst f = δ) ∧
    ∀ c, 0 < c → c < b → ∀ f,
      IsMaierSaupeOrientationMinimizer exampleLaw Prod.fst c f →
      δ ≤ maierSaupeOrientationMoment exampleLaw Prod.fst f := by
  obtain ⟨b, y, δ, hb, _, hd, _, _, hIso, hOrd, hM, _, _, hJump⟩ :=
    maierSaupe_orientation_first_order_transition exampleLaw Prod.fst measurable_fst exampleLaw_cosine
  exact ⟨b, δ, hb, hd, hIso, ⟨_, hOrd, hM⟩, hJump⟩

end Coelestis.SoftMatter
