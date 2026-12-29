import CoelestisStatements.SoftMatter.MaierSaupeTransitionParent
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

open MeasureTheory Set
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

/-- For any unit director, the cosine of the angle to a standard uniformly
distributed sphere point has the normalized uniform polar-cosine law. -/
theorem maierSaupe_sphere_cosine_uniform (n : MaierSaupeSphere) :
    Measure.map (maierSaupeSphereCosine n) maierSaupeSphereLaw = maierSaupeAngularMeasure := by
  sorry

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
  sorry

end Coelestis.SoftMatter
