import Coelestis.GeneralRelativity.QuadrupoleRadiation
import PhyslibAlpha.Mathematics.Geometry.Sphere.Profile
import Physlib.SpaceAndTime.Space.EuclideanGroup.AffineGroup

/-!
# GR-09 · Native solid-angle measure for the quadrupole luminosity

Transport the unit-sphere surface measure of the native three-dimensional
Euclidean space to Cartesian propagation directions. The native measure
has mass `4π`, and its normalization gives a probability law with the
exact orthogonal invariance required by the existing TT angular average.

For a symmetric trace-free matrix, the supplied leading-order TT flux
model therefore integrates on the actual native unit sphere to the
quadrupole luminosity. The area scale for radius `r` is `r²`. The proof
uses the native rotation/reflection invariance of the sphere measure,
with the Cartesian orthogonal action realized by an isometry in the
native orthonormal basis. Deriving the flux model from a gravitational
energy law lies outside this scope.
Catalogue id: GR-09.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Matrix

namespace Coelestis.GeneralRelativity

/-- The unit-sphere surface measure divided by `4π`, in Cartesian
direction coordinates. -/
noncomputable def quadrupoleSolidAngleMeasure : Measure QuadrupoleDirection :=
  (Measure.map (fun n : Sphere3.Sph => (Space.equivPi 3) n.1)
    ((ENNReal.ofReal (4 * Real.pi))⁻¹ • Sphere3.sphereMeasure)).comap Subtype.val

private noncomputable def normalizedNativeSphereMeasure : Measure Sphere3.Sph :=
  (ENNReal.ofReal (4 * Real.pi))⁻¹ • Sphere3.sphereMeasure

private lemma native_direction_norm (u : Sphere3.Sph) :
    ∑ i, ((Space.equivPi 3) u.1 i) ^ 2 = 1 := by
  have hu : ‖u.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using u.2
  have h := EuclideanSpace.real_norm_sq_eq (Space.basis.repr u.1)
  rw [LinearIsometryEquiv.norm_map, hu, one_pow] at h
  change ∑ i, u.1 i ^ 2 = 1
  simpa only [Space.basis_repr_apply] using h.symm

private lemma solid_angle_realization :
    ∃ direction : Sphere3.Sph → QuadrupoleDirection,
      (∀ u, (direction u).1 = (Space.equivPi 3) u.1) ∧ Continuous direction ∧
      quadrupoleSolidAngleMeasure = normalizedNativeSphereMeasure.map direction := by
  let direction (u : Sphere3.Sph) : QuadrupoleDirection :=
    ⟨(Space.equivPi 3) u.1, native_direction_norm u⟩
  have hD : Continuous direction :=
    Continuous.subtype_mk ((Space.equivPi 3).continuous.comp continuous_subtypeVal) _
  refine ⟨direction, fun _ => rfl, hD, ?_⟩
  have hClosed : IsClosed {n : Fin 3 → ℝ | ∑ i, n i ^ 2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hEmb : MeasurableEmbedding (Subtype.val : QuadrupoleDirection → Fin 3 → ℝ) :=
    MeasurableEmbedding.subtypeVal hClosed.measurableSet
  change (normalizedNativeSphereMeasure.map (Subtype.val ∘ direction)).comap Subtype.val = _
  rw [← Measure.map_map hEmb.measurable hD.measurable, hEmb.comap_map]

private lemma normalized_sphere_univ : normalizedNativeSphereMeasure univ = 1 := by
  have hPos : 0 < 4 * Real.pi := by positivity
  rw [normalizedNativeSphereMeasure, smul_apply, smul_eq_mul, Sphere3.sphereMeasure_univ]
  exact ENNReal.inv_mul_cancel ((ENNReal.ofReal_pos.mpr hPos).ne') ENNReal.ofReal_ne_top

/-- The concrete normalized solid angle is a probability measure. -/
theorem quadrupole_solid_angle_probability : IsProbabilityMeasure quadrupoleSolidAngleMeasure
 := by
  obtain ⟨direction, _, hD, hLaw⟩ := solid_angle_realization
  refine ⟨?_⟩
  rw [hLaw, Measure.map_apply hD.measurable MeasurableSet.univ, Set.preimage_univ]
  exact normalized_sphere_univ

private lemma native_orthogonal_coordinates
    (O : Matrix.orthogonalGroup (Fin 3) ℝ) (u : Space 3) :
    (Space.equivPi 3)
        ((Space.basis.repr.trans ((EuclideanGroup.orthogonalToLinearIsometryEquiv O).trans
          Space.basis.repr.symm)) u) =
      O.1 *ᵥ (Space.equivPi 3) u := by
  funext i
  change (Space.basis.repr.symm (EuclideanGroup.orthogonalToLinearIsometryEquiv O
    (Space.basis.repr u))) i = _
  rw [Space.basis_repr_symm_apply, EuclideanGroup.orthogonalToLinearIsometryEquiv_apply]
  change (O.1 *ᵥ (Space.basis.repr u).ofLp) i = _
  have hCoords : (Space.basis.repr u).ofLp = (Space.equivPi 3) u := by
    funext j
    exact Space.basis_repr_apply u j
  rw [hCoords]

/-- The actual normalized native sphere law is invariant under all
Cartesian orthogonal transformations, including reflections. -/
theorem quadrupole_solid_angle_isotropic : QuadrupoleIsotropic quadrupoleSolidAngleMeasure
 := by
  obtain ⟨direction, hCoord, hD, hLaw⟩ := solid_angle_realization
  intro O hO
  let U : Space 3 ≃ₗᵢ[ℝ] Space 3 :=
    Space.basis.repr.trans ((EuclideanGroup.orthogonalToLinearIsometryEquiv ⟨O, hO⟩).trans
      Space.basis.repr.symm)
  let R := Sphere3.sphereEquiv U
  let coords : Sphere3.Sph → Fin 3 → ℝ := fun u => (direction u).1
  have hCoords : Measurable coords := measurable_subtypeVal.comp hD.measurable
  have hCartesian : Continuous (fun n : QuadrupoleDirection => O *ᵥ n.1) := by
    refine continuous_pi fun i => ?_
    have hv (k : Fin 3) : Continuous (fun a : QuadrupoleDirection => a.1 k) :=
      (continuous_apply k).comp continuous_subtypeVal
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact ((continuous_const.mul (hv 0)).add (continuous_const.mul (hv 1))).add
      (continuous_const.mul (hv 2))
  have hComp : (fun n : QuadrupoleDirection => O *ᵥ n.1) ∘ direction = coords ∘ R := by
    funext u
    change O *ᵥ (direction u).1 = (direction (Sphere3.sphereEquiv U u)).1
    rw [hCoord, hCoord, Sphere3.sphereEquiv_coe]
    exact (native_orthogonal_coordinates ⟨O, hO⟩ u.1).symm
  have hSurface : Sphere3.sphereMeasure.map R = Sphere3.sphereMeasure :=
    (Sphere3.sphereEquiv_measurePreserving U).map_eq
  have hNormal : normalizedNativeSphereMeasure.map R = normalizedNativeSphereMeasure := by
    rw [normalizedNativeSphereMeasure, Measure.map_smul _ R.continuous.measurable.aemeasurable, hSurface]
  rw [hLaw, Measure.map_map hCartesian.measurable hD.measurable, hComp,
    ← Measure.map_map hCoords R.continuous.measurable, hNormal]
  exact (Measure.map_map measurable_subtypeVal hD.measurable).symm

/-- The supplied leading TT flux model has the standard total power when
integrated with the actual surface measure on the native unit sphere. -/
theorem einstein_quadrupole_power_native_solid_angle :
    ∃ direction : Sphere3.Sph → QuadrupoleDirection,
      (∀ u, (direction u).1 = (Space.equivPi 3) u.1) ∧ Continuous direction ∧
      ∀ (G c r : ℝ), 0 < G → 0 < c → 0 < r →
        ∀ (A : Matrix (Fin 3) (Fin 3) ℝ), Aᵀ = A → Matrix.trace A = 0 →
          r ^ 2 * (∫ u, quadrupoleFlux G c r A (direction u) ∂Sphere3.sphereMeasure) =
            G / (5 * c ^ 5) * Matrix.trace (A * A)
 := by
  obtain ⟨direction, hCoord, hD, hLaw⟩ := solid_angle_realization
  refine ⟨direction, hCoord, hD, ?_⟩
  intro G c r hG hc hr A hSymm hTrace
  let : IsProbabilityMeasure quadrupoleSolidAngleMeasure := quadrupole_solid_angle_probability
  have hPower := einsteinQuadrupolePower_isotropic G c r hG hc hr quadrupoleSolidAngleMeasure
    quadrupole_solid_angle_isotropic A hSymm hTrace
  have hFlux : Continuous (quadrupoleFlux G c r A) := by
    unfold quadrupoleFlux quadrupoleTT quadrupoleTransverse
    fun_prop
  rw [hLaw, integral_map hD.measurable.aemeasurable hFlux.aestronglyMeasurable] at hPower
  have hPos : 0 < 4 * Real.pi := by positivity
  rw [normalizedNativeSphereMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hPos.le, smul_eq_mul] at hPower
  rw [show 4 * Real.pi * r ^ 2 *
      ((4 * Real.pi)⁻¹ * ∫ u, quadrupoleFlux G c r A (direction u) ∂Sphere3.sphereMeasure) =
      r ^ 2 * (∫ u, quadrupoleFlux G c r A (direction u) ∂Sphere3.sphereMeasure) by
        field_simp [Real.pi_ne_zero]] at hPower
  exact hPower

end Coelestis.GeneralRelativity
