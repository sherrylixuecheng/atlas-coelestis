import Coelestis.SolidElectronic.WannierCircleSeed

/-! BS-10 · The identity projector on a constant complex line. -/

set_option autoImplicit false

namespace CoelestisTest.SolidElectronic
open Coelestis.SolidElectronic

example : ∃ u : C(AddCircle (1 : ℝ), ℂ), ∀ x, ‖u x‖ = 1 := by
  let P : AddCircle (1 : ℝ) → ℂ →L[ℂ] ℂ := fun _ => ContinuousLinearMap.id ℂ ℂ
  have hLine : ∀ (t : AddCircle (1 : ℝ)) (v w : ℂ),
      P t v = v → P t w = w → v ≠ 0 → ∃ a : ℂ, w = a • v := by
    intro _ v w _ _ hv
    exact ⟨w / v, (div_mul_cancel₀ _ hv).symm⟩
  obtain ⟨u, hu⟩ := wannier_circle_projector_unit_section 1 (by norm_num) P
    continuous_const (by simp [P]) (fun _ => ⟨1, by simp [P]⟩) hLine
  exact ⟨u, fun x => (hu x).2⟩

end CoelestisTest.SolidElectronic
