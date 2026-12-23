import Coelestis.SolidElectronic.WannierSectionAnalyticNormalization

/-! # BS-15 · A constant unit section survives normalization -/

set_option autoImplicit false
open Coelestis.SolidElectronic

private def unitSection (_ : ℂ) (_ : Unit) : ℂ := 1

example (z : ℂ) : wannierReflectedNormSq unitSection z = 1 := by
  simp [wannierReflectedNormSq, unitSection]

example (z : ℂ) : wannierSectionNormalized unitSection z () = 1 := by
  simp [wannierSectionNormalized, wannierReflectedNormSq, unitSection, Complex.sqrt]

example : ∃ a : ℝ, 0 < a ∧ a < 1 ∧
    DifferentiableOn ℂ (fun z => wannierSectionNormalized unitSection z ())
      {z : ℂ | |z.im| ≤ a} := by
  obtain ⟨a, ha, ha₁, _, hHol, _⟩ := wannier_normalized_section_strip unitSection 1 1
    zero_lt_one zero_lt_one (fun _ => continuous_const) (fun _ => rfl)
    (fun _ _ _ => differentiableAt_const _) (fun _ => ⟨(), one_ne_zero⟩)
  exact ⟨a, ha, ha₁, hHol ()⟩

/-- A momentum-dependent section `v(z) = (e^{iz}, 1)`: entire, `2π`-periodic and nowhere zero on
the real axis (its second component is `1`). -/
private noncomputable def phaseSection (z : ℂ) : Fin 2 → ℂ := ![Complex.exp (Complex.I * z), 1]

/-- The analytic normalization theorem applies to the dispersing section `(e^{iz}, 1)`. -/
example := wannier_normalized_section_strip phaseSection (2 * Real.pi) 1
  (by positivity) one_pos
  (fun i => by
    fin_cases i
    · exact Complex.continuous_exp.comp (continuous_const.mul continuous_id)
    · exact continuous_const)
  (fun z => by
    funext i
    fin_cases i
    · simp only [phaseSection, Matrix.cons_val_zero]
      push_cast
      rw [mul_add, Complex.exp_add, mul_comm Complex.I (2 * (Real.pi : ℂ)),
        Complex.exp_two_pi_mul_I, mul_one]
    · simp [phaseSection])
  (fun i z _ => by
    fin_cases i
    · exact (Complex.differentiable_exp.comp (differentiable_id.const_mul Complex.I)) z
    · exact differentiableAt_const _)
  (fun _ => ⟨1, by simp [phaseSection]⟩)
