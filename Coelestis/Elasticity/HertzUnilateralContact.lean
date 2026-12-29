import Coelestis.Elasticity.HertzBoussinesqExterior
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# EA-22 · Unilateral Hertz contact under the parabolic half-space model

The effective radius, modulus and load are positive. The model uses the parabolic undeformed
separation and the Boussinesq surface Green law. For the Hertz radius and peak pressure, the
pressure is compressive, the deformed gap is zero throughout the contact disk and strictly
positive outside it, pressure and gap are complementary, and the pressure carries the load.

Represent the Euclidean surface by the complex plane. Rotations preserve Lebesgue measure,
the radial pressure and the kernel's distance, reducing each field point to the positive real
axis. The existing interior, rim and exterior evaluations then give the gap conditions.
This verifies existence for the classical ansatz. Uniqueness among unrestricted pressures,
derivation of the half-space Green law and exact spherical geometry are separate problems.

Catalogue id: EA-22. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real MeasureTheory Set ContinuumMechanics.Contact ContinuumMechanics.Torsion

namespace Coelestis.Elasticity

/-- Surface potential on the Euclidean plane from a semi-ellipsoidal disk pressure. -/
noncomputable def hertzSurfacePotential (p₀ a : ℝ) (x : ℂ) : ℝ :=
  ∫ q : ℂ, p₀ * √(1 - ‖q‖ ^ 2 / a ^ 2) / ‖q - x‖

/-- Deformed gap at the Hertz parameters for the effective paraboloid and half-space. -/
noncomputable def hertzParabolicGap (F R E : ℝ) (x : ℂ) : ℝ :=
  E⁻¹ / π * hertzSurfacePotential (maxPressure F R E) (contactRadius F R E) x -
    (approach F R E - ‖x‖ ^ 2 / (2 * R))

private lemma hertz_pressure_off_disk (p₀ : ℝ) {a : ℝ} (ha : 0 < a)
    (q : ℝ × ℝ) (hq : q ∉ disk a) : hertzPressure p₀ a q = 0 := by
  have hOutside : ¬ q.1 ^ 2 + q.2 ^ 2 ≤ a ^ 2 := hq
  have hRadicand : 1 - (q.1 ^ 2 + q.2 ^ 2) / a ^ 2 ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
    exact (lt_of_not_ge hOutside).le
  simp [hertzPressure, sqrt_eq_zero'.mpr hRadicand]

private lemma hertz_axis_potential_eq (p₀ : ℝ) {a : ℝ} (ha : 0 < a) (r : ℝ) :
    hertzSurfacePotential p₀ a (r : ℂ) = hertzRadialPotential p₀ a r := by
  let kernel (q : ℝ × ℝ) :=
    hertzPressure p₀ a q / √((q.1 - r) ^ 2 + q.2 ^ 2)
  calc hertzSurfacePotential p₀ a (r : ℂ)
      = ∫ z : ℂ, kernel (Complex.measurableEquivRealProd z) := by
        unfold hertzSurfacePotential
        apply integral_congr_ae
        exact ae_of_all _ fun z => by
          dsimp only
          rw [Complex.sq_norm]
          simp only [kernel, Complex.measurableEquivRealProd_apply, hertzPressure,
            Complex.norm_def (z - (r : ℂ)), Complex.normSq_apply,
            Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
            pow_two]
    _ = ∫ q, kernel q := Complex.volume_preserving_equiv_real_prod.integral_comp' kernel
    _ = hertzRadialPotential p₀ a r := by
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
        simp [kernel, hertz_pressure_off_disk p₀ ha q hq]

private lemma hertz_potential_rotation (p₀ a : ℝ) (c : Circle) (z : ℂ) :
    hertzSurfacePotential p₀ a (rotation c z) = hertzSurfacePotential p₀ a z := by
  let kernel (q : ℂ) := p₀ * √(1 - ‖q‖ ^ 2 / a ^ 2) / ‖q - rotation c z‖
  let rot := (rotation c).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hMeasure : MeasurePreserving rot := by
    refine ⟨rot.measurable, ?_⟩
    change Measure.map (((rotation c).toLinearEquiv : ℂ →ₗ[ℝ] ℂ) : ℂ → ℂ) volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by simp [det_rotation]), det_rotation]
    simp
  calc hertzSurfacePotential p₀ a (rotation c z)
      = ∫ q : ℂ, kernel (rot q) := (hMeasure.integral_comp' kernel).symm
    _ = hertzSurfacePotential p₀ a z := by
      unfold hertzSurfacePotential
      apply integral_congr_ae
      exact ae_of_all _ fun q => by
        change p₀ * √(1 - ‖rotation c q‖ ^ 2 / a ^ 2) /
          ‖rotation c q - rotation c z‖ = _
        rw [← map_sub]
        simp only [LinearIsometryEquiv.norm_map]

/-- The potential at an arbitrary planar field point agrees with the radial disk integral. -/
theorem hertz_surfacePotential_eq_radial (p₀ : ℝ) {a : ℝ} (ha : 0 < a) (x : ℂ) :
    hertzSurfacePotential p₀ a x = hertzRadialPotential p₀ a ‖x‖ := by
  by_cases hx : x = 0
  · simpa [hx] using hertz_axis_potential_eq p₀ ha 0
  have hNorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  let c : Circle := ⟨x / (‖x‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg x), div_self hNorm])⟩
  have hRot : rotation c (‖x‖ : ℂ) = x := by
    rw [rotation_apply]
    change (x / (‖x‖ : ℂ)) * (‖x‖ : ℂ) = x
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hNorm)
  calc hertzSurfacePotential p₀ a x
      = hertzSurfacePotential p₀ a (rotation c (‖x‖ : ℂ)) := by rw [hRot]
    _ = hertzSurfacePotential p₀ a (‖x‖ : ℂ) := hertz_potential_rotation p₀ a c _
    _ = _ := hertz_axis_potential_eq p₀ ha _

/-- A load-controlled unilateral solution for positive Hertz parameters. The gap vanishes
exactly on the closed contact disk, and the pressure and gap have zero product everywhere. -/
theorem hertz_parabolic_unilateral_solution {F R E : ℝ} (hF : 0 < F) (hR : 0 < R) (hE : 0 < E) :
    let a := contactRadius F R E
    let p (x : ℂ) := hertzPressure (maxPressure F R E) a (x.re, x.im)
    (∫ x : ℂ, p x) = F ∧
      ∀ x : ℂ, 0 ≤ p x ∧ 0 ≤ hertzParabolicGap F R E x ∧
        p x * hertzParabolicGap F R E x = 0 ∧
        (hertzParabolicGap F R E x = 0 ↔ ‖x‖ ≤ a) := by
  let a := contactRadius F R E
  let p₀ := maxPressure F R E
  have ha : 0 < a := contactRadius_pos hF hR hE
  have hp₀ : 0 < p₀ := by
    change 0 < 3 * F / (2 * π * a ^ 2)
    positivity
  obtain ⟨hCompat, hLoad⟩ := hertz_halfSpace_compatible hF hR hE
  have hAmp : p₀ = 2 * a * E / (π * R) := by
    have hCube : a ^ 3 = 3 * F * R / (4 * E) :=
      contactRadius_pow_three hF.le hR.le hE.le
    have hScaled := (eq_div_iff (show 4 * E ≠ 0 by positivity)).mp hCube
    change 3 * F / (2 * π * a ^ 2) = 2 * a * E / (π * R)
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    linear_combination -π * hScaled
  refine ⟨?_, fun x => ?_⟩
  · calc
      (∫ x : ℂ, hertzPressure p₀ a (x.re, x.im)) = ∫ q, hertzPressure p₀ a q :=
        Complex.volume_preserving_equiv_real_prod.integral_comp' (hertzPressure p₀ a)
      _ = ∫ q in disk a, hertzPressure p₀ a q :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero (hertz_pressure_off_disk p₀ ha)).symm
      _ = F := hLoad
  · have hp : 0 ≤ hertzPressure p₀ a (x.re, x.im) := by
      unfold hertzPressure
      positivity
    refine ⟨hp, ?_⟩
    have hGap : hertzParabolicGap F R E x =
        E⁻¹ / π * hertzRadialPotential p₀ a ‖x‖ - (approach F R E - ‖x‖ ^ 2 / (2 * R)) := by
      unfold hertzParabolicGap
      rw [hertz_surfacePotential_eq_radial p₀ ha]
    by_cases hInside : ‖x‖ ≤ a
    · have hEval : hertzRadialPotential p₀ a ‖x‖ =
          π ^ 2 * p₀ * (2 * a ^ 2 - ‖x‖ ^ 2) / (4 * a) := by
        unfold hertzRadialPotential
        rcases hInside.lt_or_eq with hInterior | hEdge
        · exact hertz_boussinesq_integral_eq p₀ a _ ha (norm_nonneg _) hInterior
        · rw [hEdge, hertz_boussinesq_integral_edge p₀ a ha]
          field_simp [ha.ne'] <;> ring
      have hGapZero : hertzParabolicGap F R E x = 0 := by
        rw [hGap, hEval, ← hCompat ‖x‖]
        change E⁻¹ / π * (π ^ 2 * p₀ * (2 * a ^ 2 - ‖x‖ ^ 2) / (4 * a)) -
          E⁻¹ * (π * p₀ * (2 * a ^ 2 - ‖x‖ ^ 2) / (4 * a)) = 0
        field_simp [pi_ne_zero, ha.ne', hE.ne'] <;> ring
      exact ⟨hGapZero.ge, by rw [hGapZero, mul_zero], iff_of_true hGapZero hInside⟩
    · have hOutside := lt_of_not_ge hInside
      have hGapPos : 0 < hertzParabolicGap F R E x := by
        rw [hGap, hAmp]
        apply sub_pos.mpr
        exact hertz_boussinesq_no_contact_outside hR hE ha hOutside
      have hOff : (x.re, x.im) ∉ disk a := by
        change ¬ x.re ^ 2 + x.im ^ 2 ≤ a ^ 2
        have hSq := (sq_lt_sq₀ ha.le (norm_nonneg x)).2 hOutside
        rw [Complex.sq_norm, Complex.normSq_apply] at hSq
        simpa only [pow_two] using not_le_of_gt hSq
      exact ⟨hGapPos.le, by
        change hertzPressure p₀ a (x.re, x.im) * hertzParabolicGap F R E x = 0
        rw [hertz_pressure_off_disk p₀ ha _ hOff, zero_mul],
        iff_of_false hGapPos.ne' hInside⟩

end Coelestis.Elasticity
