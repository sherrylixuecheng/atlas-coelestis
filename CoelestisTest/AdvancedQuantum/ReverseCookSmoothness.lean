import Coelestis.AdvancedQuantum.ReverseCookSmoothness

/-! QA-15 · Identity comparison and vanishing interaction factors give the
whole space as the scattering sector. -/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Coelestis.AdvancedQuantum

example :
    Set.range ((LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry) = (Set.univ : Set ℂ) := by
  let A : ℝ → ℂ ≃ₗᵢ[ℂ] ℂ := fun _ => LinearIsometryEquiv.refl ℂ ℂ
  let F : ℂ → ℝ → ℂ := fun _ _ => 0
  exact reverseCook_complete_of_smoothness A (LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry
    (fun _ => tendsto_const_nhds) (D := univ) (S := univ) (by simp) (by simp)
    F F 0 le_rfl (by simp [F]) (by simp [F])
    (by simp [F]) (by simp [F, A])

end Coelestis.AdvancedQuantum
