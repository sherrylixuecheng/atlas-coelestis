import Coelestis.SolidElectronic.WannierSectionAnalyticNormalization

/-! # BS-16 · A constant unit section survives normalization -/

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
