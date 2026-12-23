import Coelestis.QuantumFieldTheory.EqualTimeCovarianceIntertwiner

/-! QF-08 supplement · a one-mode field intertwined by the sign flip `U = -1`,
with different vacuum vectors `Ω₁ = 1` and `Ω₂ = 2`. -/

set_option autoImplicit false

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory

/-- Every isometric automorphism of `ℂ` is multiplication by `C 1`. -/
theorem equalTime_complex_isometry_scalar (C : ℂ ≃ₗᵢ[ℂ] ℂ) : ∃ z : ℂ, ∀ y, C y = z • y :=
  ⟨C 1, fun y => by
    calc C y = C (y • (1 : ℂ)) := by rw [smul_eq_mul, mul_one]
      _ = y • C 1 := map_smul C y 1
      _ = C 1 • y := by rw [smul_eq_mul, smul_eq_mul, mul_comm]⟩

/-- Witness: the sign flip intertwines the scalar fields `F i = i • id`; the
target vacuum `2` spans the only simultaneous eigenline. -/
theorem signFlip_spatial_intertwining : ∀ (s : ℝ) (x : ℂ),
    (LinearIsometryEquiv.neg ℂ : ℂ ≃ₗᵢ[ℂ] ℂ) (LinearIsometryEquiv.refl ℂ ℂ x) =
      LinearIsometryEquiv.refl ℂ ℂ ((LinearIsometryEquiv.neg ℂ : ℂ ≃ₗᵢ[ℂ] ℂ) x) :=
  equalTime_spatial_intertwining_of_field_intertwining
    (LinearIsometryEquiv.neg ℂ : ℂ ≃ₗᵢ[ℂ] ℂ) (fun (_ : ℝ) (i : ℂ) => i)
    (fun _ => LinearIsometryEquiv.refl ℂ ℂ) (fun _ => LinearIsometryEquiv.refl ℂ ℂ)
    (fun i : ℂ => i • ContinuousLinearMap.id ℂ ℂ)
    (fun i : ℂ => i • ContinuousLinearMap.id ℂ ℂ)
    (1 : ℂ) (2 : ℂ) one_ne_zero
    (fun _ => by simp) (fun _ => by simp)
    (fun _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun C _ => equalTime_complex_isometry_scalar C)
    (fun y _ => ⟨y / 2, by rw [smul_eq_mul]; ring⟩)

/-- Known answer: transporting `3` along either side gives `-3`. -/
example : LinearIsometryEquiv.refl ℂ ℂ ((LinearIsometryEquiv.neg ℂ : ℂ ≃ₗᵢ[ℂ] ℂ) 3) = -3 := by
  rw [← signFlip_spatial_intertwining 0 3] <;> simp

end CoelestisTest.QuantumFieldTheory
