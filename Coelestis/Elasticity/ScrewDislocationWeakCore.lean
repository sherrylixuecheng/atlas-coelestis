import Coelestis.Elasticity.ScrewDislocation
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# EA-05 · Distributional curl and equilibrium of a Volterra screw dislocation

The native anti-plane displacement gradient and stresses of a straight
screw dislocation act on compactly supported C¹ test functions on the
whole Cartesian transverse plane. The weak curl uses
`∂ₓ βᵧ − ∂ᵧ βₓ` and gives a signed Burgers point source. The weak
divergence of the native shear stress vanishes through the core.
Both displayed integrands are absolutely integrable despite the
off-core inverse-radius singularity. Polar change of variables cancels
the radial singularity, and one-dimensional integration computes the
radial and angular derivatives of the tests.
-/

namespace Coelestis.Elasticity

open MeasureTheory Set

/-- The Cartesian weak-curl pairing density `βₓ ∂ᵧφ − βᵧ ∂ₓφ`. -/
noncomputable def screwWeakCurlDensity (b : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  screwGradX b p.1 p.2 * fderiv ℝ φ p (0, 1) -
    screwGradY b p.1 p.2 * fderiv ℝ φ p (1, 0)

/-- Native shear stresses contracted with the Cartesian gradient of an
anti-plane virtual displacement. -/
noncomputable def screwWeakStressDensity (μ b : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  screwStressXZ μ b p.1 p.2 * fderiv ℝ φ p (1, 0) +
    screwStressYZ μ b p.1 p.2 * fderiv ℝ φ p (0, 1)

open Real intervalIntegral

private noncomputable def screwCoreRadial (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

private noncomputable def screwCoreTangent (θ : ℝ) : ℝ × ℝ := (-sin θ, cos θ)

private noncomputable def screwCoreRay (r θ : ℝ) : ℝ × ℝ := (r * cos θ, r * sin θ)

private noncomputable def screwCorePolarCurl (b : ℝ) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  -(b / (2 * π)) * fderiv ℝ φ (screwCoreRay p.1 p.2) (screwCoreRadial p.2)

private noncomputable def screwCorePolarStress (μ b : ℝ) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  (μ * b / (2 * π)) * fderiv ℝ φ (screwCoreRay p.1 p.2) (screwCoreTangent p.2)

private lemma screw_core_pair_apply (D : (ℝ × ℝ) →L[ℝ] ℝ) (x y : ℝ) :
    D (x, y) = x * D (1, 0) + y * D (0, 1) := by
  have h : (x, y) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

private lemma screw_core_radius_sq (r θ : ℝ) :
    (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
  linear_combination r ^ 2 * cos_sq_add_sin_sq θ

private lemma screw_core_curl_jacobian (b : ℝ) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    |(fderivPolarCoordSymm p).det| • screwWeakCurlDensity b φ (polarCoord.symm p) =
      screwCorePolarCurl b φ p := by
  obtain ⟨r, θ⟩ := p
  have hr : 0 < r := hp.1
  have hRay : polarCoord.symm (r, θ) = screwCoreRay r θ := rfl
  rw [det_fderivPolarCoordSymm, abs_of_pos hr, hRay, smul_eq_mul]
  simp only [screwWeakCurlDensity, screwCorePolarCurl, screwCoreRadial,
    screwGradX, screwGradY]
  rw [screw_core_pair_apply _ (cos θ) (sin θ)]
  dsimp only [screwCoreRay]
  rw [screw_core_radius_sq]
  field_simp [hr.ne', pi_ne_zero]
  <;> ring

private lemma screw_core_stress_jacobian (μ b : ℝ) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    |(fderivPolarCoordSymm p).det| • screwWeakStressDensity μ b φ (polarCoord.symm p) =
      screwCorePolarStress μ b φ p := by
  obtain ⟨r, θ⟩ := p
  have hr : 0 < r := hp.1
  have hRay : polarCoord.symm (r, θ) = screwCoreRay r θ := rfl
  rw [det_fderivPolarCoordSymm, abs_of_pos hr, hRay, smul_eq_mul]
  simp only [screwWeakStressDensity, screwCorePolarStress, screwCoreTangent,
    screwStressXZ, screwStressYZ]
  rw [screw_core_pair_apply _ (-sin θ) (cos θ)]
  dsimp only [screwCoreRay]
  rw [screw_core_radius_sq]
  field_simp [hr.ne', pi_ne_zero]
  <;> ring

private lemma screw_core_radial_cutoff (φ : ℝ × ℝ → ℝ) (hs : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ r θ, R ≤ r →
      φ (screwCoreRay r θ) = 0 ∧ fderiv ℝ φ (screwCoreRay r θ) = 0 := by
  let K := tsupport φ ∪ tsupport (fderiv ℝ φ)
  have hK : IsCompact K := hs.union (hs.fderiv (𝕜 := ℝ))
  obtain ⟨B, hB, hBound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨2 * B + 1, by positivity, fun r θ hr => ?_⟩
  let p := screwCoreRay r θ
  have hx : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hy : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
  have hb : r ≤ 2 * ‖p‖ := calc
    r = p.1 * cos θ + p.2 * sin θ := by
      dsimp only [p, screwCoreRay]
      linear_combination -r * cos_sq_add_sin_sq θ
    _ ≤ |p.1 * cos θ| + |p.2 * sin θ| := add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ ‖p‖ + ‖p‖ := by
      rw [abs_mul, abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)).trans hx)
        ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)).trans hy)
    _ = _ := by ring
  have hOff : p ∉ K := fun hp => by linarith [hBound p hp]
  exact ⟨image_eq_zero_of_notMem_tsupport (fun hp => hOff (Or.inl hp)),
    image_eq_zero_of_notMem_tsupport (fun hp => hOff (Or.inr hp))⟩

private lemma screw_core_polar_continuous (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (v : ℝ → ℝ × ℝ) (hv : Continuous v) :
    Continuous (fun p : ℝ × ℝ => fderiv ℝ φ (screwCoreRay p.1 p.2) (v p.2)) := by
  have hRay : Continuous (fun p : ℝ × ℝ => screwCoreRay p.1 p.2) := by
    unfold screwCoreRay
    fun_prop
  exact ((hφ.continuous_fderiv one_ne_zero).comp hRay).clm_apply (hv.comp continuous_snd)

private lemma screw_core_polar_reduce (W w : ℝ × ℝ → ℝ) (R : ℝ)
    (hw : Continuous w) (hCut : ∀ p : ℝ × ℝ, R ≤ p.1 → w p = 0)
    (hJac : EqOn (fun p => |(fderivPolarCoordSymm p).det| • W (polarCoord.symm p))
      w polarCoord.target) :
    Integrable W ∧
      (∫ p, W p) = ∫ p in Ioc (0 : ℝ) R ×ˢ Ioo (-π) π, w p := by
  let S : Set (ℝ × ℝ) := polarCoord.target
  let K : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc (-π) π
  have hS : MeasurableSet S := polarCoord.open_target.measurableSet
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKint : IntegrableOn w K volume := hw.continuousOn.integrableOn_compact hK
  have hWint : IntegrableOn w S volume := by
    refine (hKint.integrable_indicator hK.measurableSet).integrableOn.congr_fun ?_ hS
    intro p hp
    by_cases hpK : p ∈ K
    · exact indicator_of_mem hpK w
    · have hFar : R ≤ p.1 := by
        by_contra! hlt
        exact hpK ⟨⟨hp.1.le, hlt.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
      rw [indicator_of_notMem hpK, hCut p hFar]
  have hMapInt := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure (ℝ × ℝ)) hS
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn W
  have hActualInt := hMapInt.mpr (hWint.congr_fun hJac.symm hS)
  change IntegrableOn W (polarCoord.symm '' polarCoord.target) volume at hActualInt
  rw [polarCoord.symm_image_target_eq_source] at hActualInt
  refine ⟨integrableOn_univ.mp (hActualInt.congr_set_ae polarCoord_source_ae_eq_univ.symm), ?_⟩
  rw [← integral_comp_polarCoord_symm W]
  have hEq : EqOn (fun p => p.1 • W (polarCoord.symm p)) w S := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    simpa only [det_fderivPolarCoordSymm, abs_of_pos hr] using hJac hp
  rw [setIntegral_congr_fun hS hEq]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
    (prod_mono Ioc_subset_Ioi_self subset_rfl) ?_
  intro p hp
  have hFar : R ≤ p.1 := by
    by_contra! hlt
    exact hp.2 ⟨⟨hp.1.1, hlt.le⟩, hp.1.2⟩
  exact hCut p hFar

private lemma screw_core_ray_derivative (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (r θ : ℝ) :
    HasDerivAt (fun s => φ (screwCoreRay s θ))
      (fderiv ℝ φ (screwCoreRay r θ) (screwCoreRadial θ)) r := by
  have hpoint : HasDerivAt (fun s => screwCoreRay s θ) (screwCoreRadial θ) r := by
    have hx := (hasDerivAt_id' r).mul_const (cos θ)
    have hy := (hasDerivAt_id' r).mul_const (sin θ)
    simpa only [screwCoreRay, screwCoreRadial, one_mul] using hx.prodMk hy
  exact (((hφ.differentiable one_ne_zero) _).hasFDerivAt).comp_hasDerivAt r hpoint

private lemma screw_core_angle_derivative (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (r θ : ℝ) :
    HasDerivAt (fun α => φ (screwCoreRay r α))
      (r * fderiv ℝ φ (screwCoreRay r θ) (screwCoreTangent θ)) θ := by
  have hpoint : HasDerivAt (fun α => screwCoreRay r α) (r • screwCoreTangent θ) θ := by
    have hx := (hasDerivAt_cos θ).const_mul r
    have hy := (hasDerivAt_sin θ).const_mul r
    exact hx.prodMk hy
  have h := (((hφ.differentiable one_ne_zero) _).hasFDerivAt).comp_hasDerivAt θ hpoint
  change HasDerivAt (fun α => φ (screwCoreRay r α))
    (fderiv ℝ φ (screwCoreRay r θ) (r • screwCoreTangent θ)) θ at h
  simpa only [map_smul, smul_eq_mul] using h

/-- The distributional curl is the signed Burgers parameter times the
Dirac point source. The actual Cartesian test pairing is integrable. -/
theorem screw_dislocation_weak_curl (b : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (screwWeakCurlDensity b φ) ∧
      (∫ p, screwWeakCurlDensity b φ p) = b * φ (0, 0) := by
  let w := screwCorePolarCurl b φ
  have hRadial : Continuous screwCoreRadial := by unfold screwCoreRadial; fun_prop
  have hw : Continuous w :=
    (screw_core_polar_continuous φ hφ screwCoreRadial hRadial).const_mul _
  obtain ⟨R, hR, hOff⟩ := screw_core_radial_cutoff φ hs
  have hCut (p : ℝ × ℝ) (hp : R ≤ p.1) : w p = 0 := by
    simp only [w, screwCorePolarCurl, (hOff p.1 p.2 hp).2, zero_apply, mul_zero]
  obtain ⟨hInt, hEval⟩ := screw_core_polar_reduce (screwWeakCurlDensity b φ) w R hw hCut
    (screw_core_curl_jacobian b φ)
  refine ⟨hInt, ?_⟩
  rw [hEval]
  have hSwapInt : IntegrableOn (fun p : ℝ × ℝ => w p.swap)
      (Ioo (-π) π ×ˢ Ioc (0 : ℝ) R) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hK : IsCompact (Icc (-π) π ×ˢ Icc (0 : ℝ) R) := isCompact_Icc.prod isCompact_Icc
    exact ((hw.comp continuous_swap).continuousOn.integrableOn_compact hK).mono_set
      (prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self)
  have hSwap := setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ioc (0 : ℝ) R) (Ioo (-π) π) w
  rw [← Measure.volume_eq_prod] at hSwap
  rw [← hSwap, Measure.volume_eq_prod, setIntegral_prod _ hSwapInt]
  have hRay (θ : ℝ) : (∫ r in Ioc (0 : ℝ) R, w (r, θ)) = (b / (2 * π)) * φ (0, 0) := by
    let F : ℝ → ℝ := fun r => -(b / (2 * π)) * φ (screwCoreRay r θ)
    have hF (r : ℝ) : HasDerivAt F (w (r, θ)) r :=
      (screw_core_ray_derivative φ hφ r θ).const_mul _
    have hRInt : IntervalIntegrable (fun r => w (r, θ)) volume 0 R :=
      (hw.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 R
    rw [← intervalIntegral.integral_of_le hR.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hF r) hRInt]
    have h0 : screwCoreRay 0 θ = (0, 0) := by simp [screwCoreRay]
    dsimp only [F]
    rw [(hOff R θ le_rfl).1, h0]
    ring
  calc
    _ = ∫ θ in Ioo (-π) π, (b / (2 * π)) * φ (0, 0) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      exact hRay θ
    _ = b * φ (0, 0) := by
      have hEndpoints : -π ≤ π := by linarith [pi_pos]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hEndpoints,
        intervalIntegral.integral_const, smul_eq_mul]
      field_simp [pi_ne_zero]
      <;> ring

/-- The native shear stress is weakly divergence-free on the transverse
plane including the core. The shear stress test pairing is integrable. -/
theorem screw_dislocation_weak_stress_equilibrium (μ b : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ 1 φ) (hs : HasCompactSupport φ) :
    Integrable (screwWeakStressDensity μ b φ) ∧
      (∫ p, screwWeakStressDensity μ b φ p) = 0 := by
  let w := screwCorePolarStress μ b φ
  have hTangent : Continuous screwCoreTangent := by unfold screwCoreTangent; fun_prop
  have hw : Continuous w :=
    (screw_core_polar_continuous φ hφ screwCoreTangent hTangent).const_mul _
  obtain ⟨R, _, hOff⟩ := screw_core_radial_cutoff φ hs
  have hCut (p : ℝ × ℝ) (hp : R ≤ p.1) : w p = 0 := by
    simp only [w, screwCorePolarStress, (hOff p.1 p.2 hp).2, zero_apply, mul_zero]
  obtain ⟨hInt, hEval⟩ := screw_core_polar_reduce (screwWeakStressDensity μ b φ) w R hw hCut
    (screw_core_stress_jacobian μ b φ)
  refine ⟨hInt, ?_⟩
  rw [hEval]
  have hBoxInt : IntegrableOn w (Ioc (0 : ℝ) R ×ˢ Ioo (-π) π) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hK : IsCompact (Icc 0 R ×ˢ Icc (-π) π) := isCompact_Icc.prod isCompact_Icc
    exact (hw.continuousOn.integrableOn_compact hK).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hBoxInt]
  have hAngle (r : ℝ) (hr : 0 < r) : (∫ θ in Ioo (-π) π, w (r, θ)) = 0 := by
    let F : ℝ → ℝ := fun θ => (μ * b / (2 * π * r)) * φ (screwCoreRay r θ)
    have hF (θ : ℝ) : HasDerivAt F (w (r, θ)) θ := by
      have h := (screw_core_angle_derivative φ hφ r θ).const_mul (μ * b / (2 * π * r))
      change HasDerivAt F _ θ at h
      convert h using 1
      dsimp only [w, screwCorePolarStress]
      field_simp [hr.ne', pi_ne_zero]
      <;> ring
    have hθInt : IntervalIntegrable (fun θ => w (r, θ)) volume (-π) π :=
      (hw.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-π) π
    have hEndpoints : -π ≤ π := by linarith [pi_pos]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hEndpoints,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hF θ) hθInt]
    simp only [F, screwCoreRay, cos_neg, sin_neg, sin_pi, neg_zero, sub_self]
  calc
    _ = ∫ _ in Ioc (0 : ℝ) R, (0 : ℝ) := by
      exact setIntegral_congr_fun measurableSet_Ioc (fun r hr => hAngle r hr.1)
    _ = 0 := by simp

end Coelestis.Elasticity
