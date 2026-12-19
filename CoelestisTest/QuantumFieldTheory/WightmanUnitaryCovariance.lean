import Coelestis.QuantumFieldTheory.WightmanUnitaryCovariance

/-! Known-answer checks for `WightmanUnitaryCovariance`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example :
    ∃ U : Unit →* (ℂ ≃ₗᵢ[ℂ] ℂ), ∀ a : ℂ, U () a = a := by
  obtain ⟨U, hU⟩ := wightman_unitary_covariance
    (1 : Unit →* (ℂ ≃ₗ[ℂ] ℂ)) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
    (by
      intro z
      exact subset_closure ⟨z, rfl⟩)
    (by intro g a b; rfl)
  exact ⟨U, hU ()⟩

end Coelestis.QuantumFieldTheory
