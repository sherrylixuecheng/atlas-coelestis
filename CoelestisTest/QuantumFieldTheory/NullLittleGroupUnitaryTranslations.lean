import Coelestis.QuantumFieldTheory.NullLittleGroupUnitaryTranslations

/-! QF-02 · A nonzero one-dimensional representation admits trivial translations
and the identity rotation. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example :
    ∀ (z : ℂ) (v : ℂ), (LinearIsometryEquiv.refl ℂ ℂ) v = v := by
  let T : ℂ → ℂ ≃ₗᵢ[ℂ] ℂ := fun _ => LinearIsometryEquiv.refl ℂ ℂ
  let R : ℝ → ℂ ≃ₗ[ℂ] ℂ := fun _ => LinearEquiv.refl ℂ ℂ
  exact nullLittleGroup_unitaryTranslations_trivial T R
    (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => continuous_const) (fun _ _ _ => rfl)

example : (LinearIsometryEquiv.refl ℂ ℂ) (3 + Complex.I) = 3 + Complex.I := rfl

end Coelestis.QuantumFieldTheory
