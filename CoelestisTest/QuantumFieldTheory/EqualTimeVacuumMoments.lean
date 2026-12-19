import Coelestis.QuantumFieldTheory.EqualTimeVacuumMoments

/-! A one-dimensional equal-time model with opposite vacuum phases and a nonzero moment. -/

set_option autoImplicit false

open scoped InnerProductSpace

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

private noncomputable def scalarField (_ : Unit) : ℂ →L[ℂ] ℂ :=
  (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ

private theorem oppositeVacuums_phase :
    ∃ z : ℂ, ‖z‖ = 1 ∧ (1 : ℂ) = z • (-1 : ℂ) := by
  exact equalTimeVacuum_phase (LinearIsometryEquiv.refl ℂ ℂ)
    (fun (_ : Unit) => LinearIsometryEquiv.refl ℂ ℂ)
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
    1 (-1) (by simp) (by simp) (by simp) (by simp)
    (fun w _ => ⟨-w, by simp [smul_eq_mul]⟩)

example :
    ⟪(-1 : ℂ), [(), ()].foldr (fun i v => scalarField i v) (-1)⟫_ℂ = 4 := by
  rw [← equalTimeField_vacuum_moments (LinearIsometryEquiv.refl ℂ ℂ)
    scalarField scalarField 1 (-1) (fun _ _ => rfl) oppositeVacuums_phase]
  norm_num [scalarField, smul_eq_mul, RCLike.inner_apply]

-- Different one-point functions obstruct a common intertwiner even on ℂ.
example : ¬ ∃ U : ℂ ≃ₗᵢ[ℂ] ℂ,
    (∀ (_ : Unit) v, U ((LinearIsometryEquiv.refl ℂ ℂ) v) =
      (LinearIsometryEquiv.refl ℂ ℂ) (U v)) ∧
    (∀ (_ : Unit) v, U ((ContinuousLinearMap.id ℂ ℂ) v) =
      (((2 : ℂ) • ContinuousLinearMap.id ℂ ℂ) (U v))) := by
  apply no_equalTimeIntertwiner_of_vacuum_moment_ne
    (fun (_ : Unit) => LinearIsometryEquiv.refl ℂ ℂ)
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
    (fun _ => ContinuousLinearMap.id ℂ ℂ)
    (fun _ => (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    1 1 (by simp) (by simp) (by simp)
    (fun w _ => ⟨w, by simp⟩) [()]
  norm_num [RCLike.inner_apply, smul_eq_mul]

end CoelestisTest.QuantumFieldTheory
