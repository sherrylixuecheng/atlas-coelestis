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

/-- The phase translation `T z = e^{i Re z}` on `ℂ` is a genuine continuous unitary
representation (`T π = -1 ≠ id`), so by the theorem no rotation action can make it
little-group covariant. -/
example (R : ℝ → ℂ ≃ₗ[ℂ] ℂ) :
    ¬ ∀ (θ : ℝ) (z v : ℂ),
      Complex.exp (((nullLittleTranslationRotate θ z).re : ℂ) * Complex.I) * R θ v =
        R θ (Complex.exp ((z.re : ℂ) * Complex.I) * v) := by
  intro hCov
  let T : ℂ → ℂ ≃ₗᵢ[ℂ] ℂ := fun z =>
    { toLinearEquiv := LinearEquiv.smulOfUnit
        (Units.mk0 (Complex.exp ((z.re : ℂ) * Complex.I)) (Complex.exp_ne_zero _))
      norm_map' := fun v => by
        simp [LinearEquiv.smulOfUnit, Complex.norm_exp_ofReal_mul_I] }
  have hT (z v : ℂ) : T z v = Complex.exp ((z.re : ℂ) * Complex.I) * v := rfl
  have h := nullLittleGroup_unitaryTranslations_trivial T R
    (fun v => by simp [hT])
    (fun z w v => by
      simp only [hT, Complex.add_re, Complex.ofReal_add, add_mul, Complex.exp_add]
      ring)
    (fun v => by simp only [hT]; fun_prop)
    (fun θ z v => by simp only [hT]; exact hCov θ z v)
    (Real.pi : ℂ) 1
  rw [hT, Complex.ofReal_re, Complex.exp_pi_mul_I] at h
  norm_num at h

end Coelestis.QuantumFieldTheory
