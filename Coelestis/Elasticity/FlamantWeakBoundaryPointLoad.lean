import Coelestis.Elasticity.FlamantHalfPlane
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# EA-64 · Distributional boundary load of the native Flamant stress

For the half-plane with the second Cartesian coordinate increasing into
the solid, the native Flamant stress does work `P v_y(0,0)` against the
gradient of any compactly supported C¹ virtual displacement. The stress
work is absolutely integrable through the load. Under zero extension of
the stress, the distributional divergence is consequently
`−P e_y δ_(0,0)`; the outward traction on the boundary is the opposite
sign, since its unit normal is `−e_y`. The computation uses polar
coordinates and the actual radial derivatives of both test components.
-/

namespace Coelestis.Elasticity

open MeasureTheory Set

/-- Stress contracted with the Cartesian gradient of a virtual displacement,
using the actual native Flamant normal and shear stresses. -/
noncomputable def flamantStressWorkDensity (P : ℝ) (vx vy : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  flamantSigmaXX P p.1 p.2 * fderiv ℝ vx p (1, 0) +
    flamantSigmaXY P p.1 p.2 * fderiv ℝ vx p (0, 1) +
    (flamantSigmaXY P p.1 p.2 * fderiv ℝ vy p (1, 0) +
      flamantSigmaYY P p.1 p.2 * fderiv ℝ vy p (0, 1))

open scoped Topology
open Real intervalIntegral

private noncomputable def flamantDirection (θ : ℝ) : ℝ × ℝ := (cos θ, sin θ)

private noncomputable def flamantRay (r θ : ℝ) : ℝ × ℝ := (r * cos θ, r * sin θ)

private noncomputable def flamantPolarWork (P : ℝ) (vx vy : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(2 * P / π) * sin p.2 *
    (cos p.2 * fderiv ℝ vx (flamantRay p.1 p.2) (flamantDirection p.2) +
      sin p.2 * fderiv ℝ vy (flamantRay p.1 p.2) (flamantDirection p.2))

private lemma flamant_polar_target_subset :
    Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π ⊆ polarCoord.target :=
  prod_mono subset_rfl (fun _ h => ⟨(neg_lt_zero.mpr pi_pos).trans h.1, h.2⟩)

private lemma flamant_polar_image :
    polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) = univ ×ˢ Ioi (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    exact ⟨mem_univ _, mul_pos hr (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)⟩
  · intro hx
    have hy : 0 < x.2 := hx.2
    have hs : x ∈ polarCoord.source := Or.inr hy.ne'
    have hq : polarCoord x ∈ polarCoord.target := polarCoord.map_source hs
    have hBack := polarCoord.left_inv hs
    have hY : (polarCoord x).1 * sin (polarCoord x).2 = x.2 := congrArg Prod.snd hBack
    have hSin : 0 < sin (polarCoord x).2 := by
      rw [← hY] at hy
      exact pos_of_mul_pos_right hy hq.1.le
    have hAngle : 0 < (polarCoord x).2 := by
      by_contra! h
      exact hSin.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le h hq.2.1.le)
    exact ⟨polarCoord x, ⟨hq.1, hAngle, hq.2.2⟩, hBack⟩

private lemma flamant_direction_eval (D : (ℝ × ℝ) →L[ℝ] ℝ) (θ : ℝ) :
    D (flamantDirection θ) = cos θ * D (1, 0) + sin θ * D (0, 1) := by
  have hDir : flamantDirection θ =
      (cos θ) • ((1, 0) : ℝ × ℝ) + (sin θ) • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp [flamantDirection]
  simp only [hDir, map_add, map_smul, smul_eq_mul]

private lemma flamant_work_polar (P : ℝ) (vx vy : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π) :
    |(fderivPolarCoordSymm p).det| • flamantStressWorkDensity P vx vy (polarCoord.symm p) =
      flamantPolarWork P vx vy p := by
  obtain ⟨r, θ⟩ := p
  have hr : 0 < r := hp.1
  have hPoint : polarCoord.symm (r, θ) = flamantRay r θ := rfl
  have hRad : (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 := by
    calc
      _ = r ^ 2 * (cos θ ^ 2 + sin θ ^ 2) := by ring
      _ = _ := by rw [cos_sq_add_sin_sq, mul_one]
  rw [det_fderivPolarCoordSymm, abs_of_pos hr, hPoint]
  simp only [flamantStressWorkDensity, flamantPolarWork, flamant_direction_eval,
    smul_eq_mul, flamantSigmaXX, flamantSigmaXY, flamantSigmaYY]
  dsimp only [flamantRay]
  rw [hRad]
  field_simp [hr.ne', pi_ne_zero]
  ring

private lemma flamant_ray_norm_bound (r θ : ℝ) :
    r ≤ 2 * ‖flamantRay r θ‖ := by
  let p := flamantRay r θ
  have hAx : |p.1| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le p
  have hAy : |p.2| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le p
  calc
    r = p.1 * cos θ + p.2 * sin θ := by
      dsimp only [p, flamantRay]
      linear_combination -r * cos_sq_add_sin_sq θ
    _ ≤ |p.1 * cos θ| + |p.2 * sin θ| := add_le_add (le_abs_self _) (le_abs_self _)
    _ ≤ ‖p‖ + ‖p‖ := by
      rw [abs_mul, abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one θ)).trans hAx)
        ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)).trans hAy)
    _ = _ := by ring

private lemma flamant_radial_cutoff (vx vy : ℝ × ℝ → ℝ)
    (hSx : HasCompactSupport vx) (hSy : HasCompactSupport vy) :
    ∃ R : ℝ, 0 < R ∧ ∀ r θ, R ≤ r →
      vx (flamantRay r θ) = 0 ∧ vy (flamantRay r θ) = 0 ∧
      fderiv ℝ vx (flamantRay r θ) = 0 ∧ fderiv ℝ vy (flamantRay r θ) = 0 := by
  let K := (tsupport vx ∪ tsupport vy) ∪
    (tsupport (fderiv ℝ vx) ∪ tsupport (fderiv ℝ vy))
  have hK : IsCompact K := (IsCompact.union hSx hSy).union
    (IsCompact.union (hSx.fderiv (𝕜 := ℝ)) (hSy.fderiv (𝕜 := ℝ)))
  obtain ⟨B, hB, hBound⟩ := hK.isBounded.exists_pos_norm_le
  refine ⟨2 * B + 1, by positivity, fun r θ hr => ?_⟩
  have hOff : flamantRay r θ ∉ K := by
    intro hIn
    linarith [hBound _ hIn, flamant_ray_norm_bound r θ]
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hOff (Or.inl (Or.inl h))),
    image_eq_zero_of_notMem_tsupport (fun h => hOff (Or.inl (Or.inr h))),
    image_eq_zero_of_notMem_tsupport (fun h => hOff (Or.inr (Or.inl h))),
    image_eq_zero_of_notMem_tsupport (fun h => hOff (Or.inr (Or.inr h)))⟩

private lemma flamant_polar_work_continuous (P : ℝ) (vx vy : ℝ × ℝ → ℝ)
    (hCx : ContDiff ℝ 1 vx) (hCy : ContDiff ℝ 1 vy) :
    Continuous (flamantPolarWork P vx vy) := by
  have hDx : Continuous (fderiv ℝ vx) := hCx.continuous_fderiv one_ne_zero
  have hDy : Continuous (fderiv ℝ vy) := hCy.continuous_fderiv one_ne_zero
  have hRay : Continuous (fun p : ℝ × ℝ => flamantRay p.1 p.2) := by
    dsimp only [flamantRay]
    fun_prop
  have hDir : Continuous (fun p : ℝ × ℝ => flamantDirection p.2) := by
    dsimp only [flamantDirection]
    fun_prop
  have h1 := (hDx.comp hRay).clm_apply hDir
  have h2 := (hDy.comp hRay).clm_apply hDir
  unfold flamantPolarWork
  fun_prop

private lemma flamant_ray_derivative (v : ℝ × ℝ → ℝ) (hv : ContDiff ℝ 1 v)
    (r θ : ℝ) :
    HasDerivAt (fun s => v (flamantRay s θ))
      (fderiv ℝ v (flamantRay r θ) (flamantDirection θ)) r := by
  have hpoint : HasDerivAt (fun s => flamantRay s θ) (flamantDirection θ) r := by
    have hx := (hasDerivAt_id' r).mul_const (cos θ)
    have hy := (hasDerivAt_id' r).mul_const (sin θ)
    simpa only [flamantRay, flamantDirection, one_mul] using hx.prodMk hy
  exact (((hv.differentiable one_ne_zero) _).hasFDerivAt).comp_hasDerivAt r hpoint

private lemma flamant_ray_integral (P R : ℝ) (hR : 0 < R) (vx vy : ℝ × ℝ → ℝ)
    (hCx : ContDiff ℝ 1 vx) (hCy : ContDiff ℝ 1 vy) (θ : ℝ)
    (hx : vx (flamantRay R θ) = 0) (hy : vy (flamantRay R θ) = 0) :
    (∫ r in Ioc (0 : ℝ) R, flamantPolarWork P vx vy (r, θ)) =
      (2 * P / π) * sin θ * (cos θ * vx (0, 0) + sin θ * vy (0, 0)) := by
  let F : ℝ → ℝ := fun r => -(2 * P / π) * sin θ *
    (cos θ * vx (flamantRay r θ) + sin θ * vy (flamantRay r θ))
  have hF (r : ℝ) : HasDerivAt F (flamantPolarWork P vx vy (r, θ)) r := by
    exact (((flamant_ray_derivative vx hCx r θ).const_mul (cos θ)).add
      ((flamant_ray_derivative vy hCy r θ).const_mul (sin θ))).const_mul (-(2 * P / π) * sin θ)
  have hInt : IntervalIntegrable (fun r => flamantPolarWork P vx vy (r, θ)) volume 0 R :=
    ((flamant_polar_work_continuous P vx vy hCx hCy).comp
      (continuous_id.prodMk continuous_const)).intervalIntegrable 0 R
  rw [← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hF r) hInt]
  simp only [F, hx, hy, mul_zero, add_zero, zero_sub]
  simp only [flamantRay, zero_mul]
  ring

private lemma flamant_angle_integral (P a b : ℝ) :
    (∫ θ in Ioo (0 : ℝ) π, (2 * P / π) * sin θ * (cos θ * a + sin θ * b)) = P * b := by
  have hX : (∫ θ in (0 : ℝ)..π, sin θ * cos θ) = 0 := by
    simpa using integral_sin_pow_mul_cos_pow_odd (a := (0 : ℝ)) (b := π) 1 0
  have hY : (∫ θ in (0 : ℝ)..π, sin θ ^ 2) = π / 2 := by
    rw [integral_sin_sq, sin_zero, sin_pi]
    ring
  have hF : IntervalIntegrable (fun θ => (2 * P / π * a) * (sin θ * cos θ)) volume 0 π := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hG : IntervalIntegrable (fun θ => (2 * P / π * b) * sin θ ^ 2) volume 0 π := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le pi_pos.le]
  calc
    _ = ∫ θ in (0 : ℝ)..π, (2 * P / π * a) * (sin θ * cos θ) +
        (2 * P / π * b) * sin θ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro θ _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add hF hG, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hX, hY]
      field_simp [pi_ne_zero]
      ring

/-- The actual Flamant stress work is absolutely integrable over the solid and
its weak value is the action of the outward boundary force at the origin. -/
theorem flamant_half_plane_boundary_point_load (P : ℝ) (vx vy : ℝ × ℝ → ℝ)
    (hCx : ContDiff ℝ 1 vx) (hCy : ContDiff ℝ 1 vy)
    (hSx : HasCompactSupport vx) (hSy : HasCompactSupport vy) :
    IntegrableOn (flamantStressWorkDensity P vx vy)
        (univ ×ˢ Ioi (0 : ℝ)) volume ∧
      (∫ p in univ ×ˢ Ioi (0 : ℝ), flamantStressWorkDensity P vx vy p) = P * vy (0, 0) := by
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) π
  let w := flamantPolarWork P vx vy
  let W := flamantStressWorkDensity P vx vy
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have hSub : S ⊆ polarCoord.target := flamant_polar_target_subset
  have hWJac : EqOn (fun p => |(fderivPolarCoordSymm p).det| • W (polarCoord.symm p)) w S :=
    fun p hp => flamant_work_polar P vx vy p hp
  have hw : Continuous w := flamant_polar_work_continuous P vx vy hCx hCy
  obtain ⟨R, hR, hOff⟩ := flamant_radial_cutoff vx vy hSx hSy
  have hwCut (p : ℝ × ℝ) (hp : R ≤ p.1) : w p = 0 := by
    obtain ⟨-, -, hDX, hDY⟩ := hOff p.1 p.2 hp
    simp only [w, flamantPolarWork, hDX, hDY, zero_apply, mul_zero, add_zero]
  let K : Set (ℝ × ℝ) := Icc 0 R ×ˢ Icc 0 π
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
      rw [indicator_of_notMem hpK, hwCut p hFar]
  have hInj : InjOn polarCoord.symm S := polarCoord.symm.injOn.mono hSub
  have hMapInt := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure (ℝ × ℝ)) hS
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) hInj W
  have hActualInt := hMapInt.mpr (hWint.congr_fun hWJac.symm hS)
  have hMap := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (ℝ × ℝ)) hS
      (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) hInj W
  have himage : polarCoord.symm '' S = univ ×ˢ Ioi (0 : ℝ) := flamant_polar_image
  rw [himage] at hActualInt hMap
  refine ⟨hActualInt, ?_⟩
  change (∫ p in univ ×ˢ Ioi (0 : ℝ), W p) = _
  rw [hMap, setIntegral_congr_fun hS hWJac]
  have hCut : (∫ p in S, w p) = ∫ p in Ioc (0 : ℝ) R ×ˢ Ioo 0 π, w p := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS
      (prod_mono Ioc_subset_Ioi_self subset_rfl) ?_
    intro p hp
    have hFar : R ≤ p.1 := by
      by_contra! hlt
      exact hp.2 ⟨⟨hp.1.1, hlt.le⟩, hp.1.2⟩
    exact hwCut p hFar
  rw [hCut]
  have hSwapInt : IntegrableOn (fun p : ℝ × ℝ => w p.swap)
      (Ioo (0 : ℝ) π ×ˢ Ioc (0 : ℝ) R) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    have hComp : IsCompact (Icc (0 : ℝ) π ×ˢ Icc (0 : ℝ) R) := isCompact_Icc.prod isCompact_Icc
    refine ((hw.comp continuous_swap).continuousOn.integrableOn_compact hComp).mono_set ?_
    exact prod_mono Ioo_subset_Icc_self Ioc_subset_Icc_self
  have hSwap := setIntegral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (Ioc (0 : ℝ) R) (Ioo (0 : ℝ) π) w
  rw [← Measure.volume_eq_prod] at hSwap
  rw [← hSwap, Measure.volume_eq_prod, setIntegral_prod _ hSwapInt]
  calc
    _ = ∫ θ in Ioo (0 : ℝ) π, (2 * P / π) * sin θ *
      (cos θ * vx (0, 0) + sin θ * vy (0, 0)) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
      obtain ⟨hx, hy, -, -⟩ := hOff R θ le_rfl
      exact flamant_ray_integral P R hR vx vy hCx hCy θ hx hy
    _ = _ := flamant_angle_integral P (vx (0, 0)) (vy (0, 0))

end Coelestis.Elasticity
