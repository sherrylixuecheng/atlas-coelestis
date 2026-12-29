import Coelestis.SoftMatter.MaierSaupeTransitionParent
import Coelestis.NuclearPhysics.BohrWheelerCoulombCoefficient
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# PS-14 · Maier–Saupe equilibrium on the standard unit sphere

Normalize Mathlib's Lebesgue `toSphere` measure by 4π. The cosine relative
to any unit director is a uniform polar coordinate by the hat-box
formula and isometry invariance of the sphere measure. Thus the
fixed-axis scalar transition applies to all finite-entropy densities on
this actual sphere, with no assumed cosine-law hypothesis.
-/

set_option autoImplicit false

open MeasureTheory Set Coelestis.NuclearPhysics
open scoped ENNReal InnerProductSpace

namespace Coelestis.SoftMatter

/-- The unit sphere of three-dimensional Euclidean space. -/
noncomputable abbrev MaierSaupeSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The standard surface probability law on the unit sphere. -/
noncomputable def maierSaupeSphereLaw : Measure MaierSaupeSphere :=
  (ENNReal.ofReal (4 * Real.pi))⁻¹ • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- The polar cosine relative to a unit director. -/
noncomputable def maierSaupeSphereCosine (n z : MaierSaupeSphere) : ℝ :=
  ⟪(n : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫_ℝ

private theorem sphereCosine_measurable (n : MaierSaupeSphere) :
    Measurable (maierSaupeSphereCosine n) :=
  (continuous_const.inner continuous_subtypeVal).measurable

private theorem sphereMeasure_map_director (n : MaierSaupeSphere) :
    sphereMeasure.map (fun x : EuclideanSpace ℝ (Fin 3) =>
      ⟪(n : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ) =
      ENNReal.ofReal (2 * Real.pi) • volume.restrict (Ioo (-1 : ℝ) 1) := by
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hn : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using n.property
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ℝ ∙ ((n : EuclideanSpace ℝ (Fin 3)) - e))ᗮ.reflection
  have hL : L n = e := Submodule.reflection_sub (hn.trans he.symm)
  let H : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => x 0
  have hH : Measurable H := by
    dsimp [H]
    fun_prop
  have hc : (fun x : EuclideanSpace ℝ (Fin 3) => ⟪(n : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ) =
      H ∘ L := by
    funext x
    calc
      ⟪(n : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ = ⟪L n, L x⟫_ℝ := (L.inner_map_map _ _).symm
      _ = H (L x) := by
        rw [hL]
        simp [H, e, EuclideanSpace.inner_single_left]
  rw [hc, ← Measure.map_map hH L.continuous.measurable, sphereMeasure_map_isometry]
  exact sphereMeasure_map_coord

/-- For any unit director, the cosine of the angle to a standard uniformly
distributed sphere point has the normalized uniform polar-cosine law. -/
theorem maierSaupe_sphere_cosine_uniform (n : MaierSaupeSphere) :
    Measure.map (maierSaupeSphereCosine n) maierSaupeSphereLaw = maierSaupeAngularMeasure := by
  have hEmbed : Measurable (Subtype.val : MaierSaupeSphere → EuclideanSpace ℝ (Fin 3)) :=
    measurable_subtypeVal
  have hInner : Measurable (fun x : EuclideanSpace ℝ (Fin 3) =>
      ⟪(n : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  have hMap :
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).map (maierSaupeSphereCosine n) =
        sphereMeasure.map (fun x : EuclideanSpace ℝ (Fin 3) =>
          ⟪(n : EuclideanSpace ℝ (Fin 3)), x⟫_ℝ) := by
    rw [sphereMeasure, Measure.map_map hInner hEmbed]
    rfl
  rw [maierSaupeSphereLaw, Measure.map_smul _ (sphereCosine_measurable n).aemeasurable,
    hMap, sphereMeasure_map_director, restrict_Ioo_eq_restrict_Ioc,
    maierSaupeAngularMeasure, smul_smul]
  have hπ : 0 < Real.pi := Real.pi_pos
  have hc : (4 * Real.pi)⁻¹ * (2 * Real.pi) = (2 : ℝ)⁻¹ := by
    field_simp [hπ.ne']
    <;> ring
  have hFactor : (ENNReal.ofReal (4 * Real.pi))⁻¹ * ENNReal.ofReal (2 * Real.pi) =
      (2 : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (show 0 < 4 * Real.pi by positivity),
      ← ENNReal.ofReal_mul (by positivity), hc, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [hFactor]

/-- The standard sphere has an isotropic–ordered fixed-axis coexistence
point, unique isotropic equilibrium at weaker coupling, and a uniform
positive order jump for every stronger-coupling equilibrium. -/
theorem maierSaupe_sphere_first_order_transition (n : MaierSaupeSphere) :
    let μ := maierSaupeSphereLaw
    let c := maierSaupeSphereCosine n
    ∃ b₀ y δ : ℝ, 1 / 10 < b₀ ∧ 0 < y ∧ 0 < δ ∧ δ = 2 * b₀ * y ∧
      maierSaupeOrientationMoment μ c (fun _ => 1) = 0 ∧
      IsMaierSaupeOrientationMinimizer μ c b₀ (fun _ => 1) ∧
      IsMaierSaupeOrientationMinimizer μ c b₀ (fun z => maierSaupeGibbsDensity y (c z)) ∧
      maierSaupeOrientationMoment μ c (fun z => maierSaupeGibbsDensity y (c z)) = δ ∧
      (∀ b : ℝ, 0 < b → ∃ f, IsMaierSaupeOrientationMinimizer μ c b f) ∧
      (∀ b : ℝ, b₀ < b → IsMaierSaupeOrientationMinimizer μ c b (fun _ => 1) ∧
        ∀ f, IsMaierSaupeOrientationMinimizer μ c b f → f =ᵐ[μ] fun _ => 1) ∧
      (∀ b : ℝ, 0 < b → b < b₀ → ∀ f, IsMaierSaupeOrientationMinimizer μ c b f →
        δ ≤ maierSaupeOrientationMoment μ c f) := by
  exact maierSaupe_orientation_first_order_transition maierSaupeSphereLaw
    (maierSaupeSphereCosine n) (sphereCosine_measurable n) (maierSaupe_sphere_cosine_uniform n)

end Coelestis.SoftMatter
