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

open scoped InnerProductSpace in
/-- The non-trivial unitary group `unitary ℂ` acting on `A = ℂ` by multiplication:
the Gram data are invariant, so the action lifts to unitaries with `U u 1 = u`. -/
example : ∃ U : unitary ℂ →* (ℂ ≃ₗᵢ[ℂ] ℂ), ∀ (u : unitary ℂ), U u 1 = (u : ℂ) := by
  obtain ⟨U, hU⟩ := wightman_unitary_covariance
    (DistribMulAction.toModuleAut ℂ ℂ : unitary ℂ →* (ℂ ≃ₗ[ℂ] ℂ))
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) denseRange_id
    (by
      intro g a b
      show ⟪(g : ℂ) * a, (g : ℂ) * b⟫_ℂ = ⟪a, b⟫_ℂ
      rw [RCLike.inner_apply', RCLike.inner_apply', map_mul]
      have hg : (starRingEnd ℂ) (g : ℂ) * g = 1 := Unitary.star_mul_self_of_mem g.2
      linear_combination (starRingEnd ℂ a * b) * hg)
  refine ⟨U, fun u => ?_⟩
  have h := hU u 1
  simp only [LinearMap.id_apply] at h
  rw [h]
  show (u : ℂ) * 1 = u
  rw [mul_one]

end Coelestis.QuantumFieldTheory
