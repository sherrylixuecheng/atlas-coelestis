import Coelestis.SoftMatter.MaierSaupeEigenPairIdentity

/-! Tests for PS-14's eigenframe rotation identity. The uniform law on the unit sphere (radial
projection of the standard Gaussian, as in the PS-07 tests) is carried by the sphere and invariant
under the rotations of the `(0, 1)` plane, so all hypotheses hold together. -/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter.MaierSaupeEigen

open MeasureTheory ProbabilityTheory Filter
open Coelestis.SoftMatter

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma rot_apply (t : ℝ) (x : E3) (k : Fin 3) :
    maierSaupePlaneRotation 0 1 t x k =
      if k = 0 then Real.cos t * x 0 - Real.sin t * x 1
      else if k = 1 then Real.sin t * x 0 + Real.cos t * x 1 else x k := rfl

/-- The `(0, 1)`-plane rotation as a linear isometry equivalence. -/
private noncomputable def rot01 (t : ℝ) : E3 ≃ₗᵢ[ℝ] E3 where
  toFun := maierSaupePlaneRotation 0 1 t
  invFun := maierSaupePlaneRotation 0 1 (-t)
  map_add' x y := by
    ext k; fin_cases k <;> simp [rot_apply] <;> ring
  map_smul' c x := by
    ext k; fin_cases k <;> simp [rot_apply] <;> ring
  left_inv x := by
    ext k; fin_cases k <;> simp [rot_apply, Real.cos_neg, Real.sin_neg]
    · linear_combination x 0 * Real.sin_sq_add_cos_sq t
    · linear_combination x 1 * Real.sin_sq_add_cos_sq t
  right_inv x := by
    ext k; fin_cases k <;> simp [rot_apply, Real.cos_neg, Real.sin_neg]
    · linear_combination x 0 * Real.sin_sq_add_cos_sq t
    · linear_combination x 1 * Real.sin_sq_add_cos_sq t
  norm_map' x := by
    change ‖maierSaupePlaneRotation 0 1 t x‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_three, rot_apply, Real.norm_eq_abs, sq_abs]
    simp
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.sin_sq_add_cos_sq t

private noncomputable def toSphere (x : E3) : E3 := (1 / ‖x‖) • x

private lemma toSphere_comm (U : E3 ≃ₗᵢ[ℝ] E3) (x : E3) : U (toSphere x) = toSphere (U x) := by
  simp [toSphere]

private lemma measurable_toSphere : Measurable toSphere := by
  unfold toSphere; fun_prop

private lemma stdGaussian_zero : stdGaussian E3 {0} = 0 := by
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have hpre : (WithLp.toLp 2 : (Fin 3 → ℝ) → E3) ⁻¹' {0} = Set.univ.pi fun _ => {0} := by
    ext x; simp [funext_iff]
  rw [hpre, Measure.pi_pi]
  have h0 : gaussianReal 0 1 {0} = 0 :=
    gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  simp [h0]

private noncomputable def sphereLaw : Measure E3 := (stdGaussian E3).map toSphere

private instance : IsProbabilityMeasure sphereLaw := by
  rw [sphereLaw]; infer_instance

private lemma sphereLaw_iso (U : E3 ≃ₗᵢ[ℝ] E3) : sphereLaw.map U = sphereLaw := by
  rw [sphereLaw, Measure.map_map U.continuous.measurable measurable_toSphere]
  have : (U ∘ toSphere) = toSphere ∘ U := funext (toSphere_comm U)
  rw [this, ← Measure.map_map measurable_toSphere U.continuous.measurable, stdGaussian_map U]

private lemma sphereLaw_norm : ∀ᵐ x ∂sphereLaw, ‖x‖ = 1 := by
  rw [sphereLaw, ae_map_iff measurable_toSphere.aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const)]
  have hne : ∀ᵐ x ∂(stdGaussian E3), x ≠ 0 := by
    rw [ae_iff]; simpa using stdGaussian_zero
  filter_upwards [hne] with x hx
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  simp [toSphere, norm_smul, hx']

private lemma sphereLaw_rot (t : ℝ) : sphereLaw.map (maierSaupePlaneRotation 0 1 t) = sphereLaw :=
  sphereLaw_iso (rot01 t)

/-! Non-vacuity: at `α = 0` the eigenvalues `λₖ = ∫ xₖ² dμ` satisfy self-consistency, and the
theorem then yields `∫ x₀² dμ = ∫ x₁² dμ` for the uniform law on the sphere. -/
example : (∫ x, x 0 ^ 2 ∂sphereLaw) = ∫ x, x 1 ^ 2 ∂sphereLaw := by
  have h := maierSaupe_eigen_equal_of_lt_two sphereLaw sphereLaw_norm 0 1 (by decide) sphereLaw_rot
    0 (by norm_num) (fun k => ∫ x, x k ^ 2 ∂sphereLaw) (fun k => by simp [maierSaupeEigenWeight])
  exact h

/-! Known answers for the definitions. -/
example (lam : Fin 3 → ℝ) (x : E3) : maierSaupeEigenWeight 0 lam x = 1 := by
  simp [maierSaupeEigenWeight]

example : maierSaupePlaneRotation 0 1 (Real.pi / 2) (EuclideanSpace.single 0 1) 1 = 1 := by
  simp [rot_apply]

end CoelestisTest.SoftMatter.MaierSaupeEigen
