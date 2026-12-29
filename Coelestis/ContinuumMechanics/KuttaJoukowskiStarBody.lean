import Coelestis.ContinuumMechanics.KuttaJoukowski
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-!
# Pressure lift on a smooth star-shaped body (FL-12)

The body is bounded by a positive, twice continuously differentiable periodic radial
profile about the origin, parametrized counterclockwise with one turn on `[0,1]`.
The given complex velocity is holomorphic in the strict exterior and has a continuous
trace on its closure. The streamline and Bernoulli conditions apply on the surface.
Radial interpolation to a larger circle takes the open strip into the exterior.
The integral of the closed form `W² dz` is preserved, so the existing far-field
calculation gives zero pressure drag and lift `−ρ U Γ` for counterclockwise-positive
circulation. The result concerns the force for a supplied steady potential flow.
-/

set_option autoImplicit false
set_option maxHeartbeats 350000

open Asymptotics Bornology Complex MeasureTheory Set
open scoped Topology unitInterval ComplexConjugate

namespace Coelestis.ContinuumMechanics

/-- The counterclockwise polar boundary with one turn in unit parameter time. -/
noncomputable def starBodyCurve (r : ℝ → ℝ) (t : ℝ) : ℂ :=
  circleMap 0 (r t) (2 * Real.pi * t)

/-- Points strictly beyond the radial body surface along a ray. -/
noncomputable def starBodyExterior (r : ℝ → ℝ) : Set ℂ :=
  {z | ∃ t ∈ Icc (0 : ℝ) 1, ∃ d : ℝ, r t < d ∧ z = circleMap 0 d (2 * Real.pi * t)}

private theorem starBodyCurve_smooth (r : ℝ → ℝ) (hSmooth : ContDiff ℝ 2 r) :
    ContDiff ℝ 2 (starBodyCurve r) := by
  unfold starBodyCurve
  simp only [circleMap_zero]
  exact (Complex.ofRealCLM.contDiff.comp hSmooth).mul
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
      contDiff_const).cexp

private theorem starBodyCurve_closed (r : ℝ → ℝ) (hPeriodic : Function.Periodic r 1) :
    starBodyCurve r 1 = starBodyCurve r 0 := by
  have hr : r 1 = r 0 := by simpa using hPeriodic 0
  have hAngle : circleMap 0 (r 0) (2 * Real.pi) = circleMap 0 (r 0) 0 := by
    simpa using periodic_circleMap 0 (r 0) 0
  simpa only [starBodyCurve, mul_one, mul_zero, hr] using hAngle

private theorem starBodyCurve_mem_closure (r : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    starBodyCurve r t ∈ closure (starBodyExterior r) := by
  have hContinuous : Continuous (fun d : ℝ => circleMap 0 d (2 * Real.pi * t)) := by
    simp only [circleMap_zero]
    exact Complex.ofRealCLM.continuous.mul continuous_const
  have hRadius : r t ∈ closure (Ioi (r t)) := by
    rw [closure_Ioi]
    exact mem_Ici.mpr (le_refl (r t))
  change circleMap 0 (r t) (2 * Real.pi * t) ∈ closure (starBodyExterior r)
  exact map_mem_closure (f := fun d : ℝ => circleMap 0 d (2 * Real.pi * t))
    hContinuous hRadius fun d hd => ⟨t, ht, d, hd, rfl⟩

private theorem starBodyExterior_contains_circle_exterior (r : ℝ → ℝ) (R : ℝ)
    (hEncloses : ∀ t ∈ Icc (0 : ℝ) 1, r t < R) :
    {z : ℂ | R ≤ ‖z‖} ⊆ starBodyExterior r := by
  intro z hz
  have hNorm : z ∈ Metric.sphere (0 : ℂ) |‖z‖| := by
    simp [abs_of_nonneg (norm_nonneg z)]
  rw [← image_circleMap_Ioc] at hNorm
  obtain ⟨θ, hθ, hMap⟩ := hNorm
  let t := θ / (2 * Real.pi)
  have ht : t ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hθ.1.le Real.two_pi_pos.le,
      (div_le_iff₀ Real.two_pi_pos).mpr (by simpa using hθ.2)⟩
  refine ⟨t, ht, ‖z‖, (hEncloses t ht).trans_le hz, ?_⟩
  have hAngle : 2 * Real.pi * t = θ := by
    dsimp [t]
    field_simp [Real.pi_ne_zero]
  rw [hAngle]
  exact hMap.symm

private theorem curveIntegral_mul_eq_parametric {a b : ℂ}
    (F : ℂ → ℂ) (γ : Path a b) (g : ℝ → ℂ)
    (hγ : ∀ t : I, γ t = g t) (hg : Differentiable ℝ g) :
    curveIntegral (fun z => ContinuousLinearMap.mul ℂ ℂ (F z)) γ =
      ∫ t in (0 : ℝ)..1, F (g t) * deriv g t := by
  have hExtend : EqOn γ.extend g (Icc (0 : ℝ) 1) :=
    fun t ht => (γ.extend_apply ht).trans (hγ ⟨t, ht⟩)
  rw [curveIntegral_def]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hDeriv : derivWithin γ.extend (Icc (0 : ℝ) 1) t = deriv g t :=
    (derivWithin_congr hExtend (hExtend ht')).trans
      (((hg t).hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc_zero_one t ht'))
  rw [curveIntegralFun_def, hDeriv, hExtend ht', ContinuousLinearMap.mul_apply']

private theorem unit_parameter_circle_integral (F : ℂ → ℂ) (R : ℝ) :
    (∫ t in (0 : ℝ)..1, F (circleMap 0 R (2 * Real.pi * t)) *
      deriv (fun u : ℝ => circleMap 0 R (2 * Real.pi * u)) t) = ∮ z in C(0, R), F z := by
  let g (t : ℝ) := circleMap 0 R (2 * Real.pi * t)
  let f (θ : ℝ) := deriv (circleMap 0 R) θ • F (circleMap 0 R θ)
  have hg (t : ℝ) : deriv g t = (2 * Real.pi) • deriv (circleMap 0 R) (2 * Real.pi * t) := by
    have hArg : HasDerivAt (fun u : ℝ => 2 * Real.pi * u) (2 * Real.pi) t :=
      hasDerivAt_const_mul _
    have hd := (hasDerivAt_circleMap 0 R (2 * Real.pi * t)).scomp t hArg
    change HasDerivAt g ((2 * Real.pi) • (circleMap 0 R (2 * Real.pi * t) * Complex.I)) t at hd
    rw [deriv_circleMap]
    exact hd.deriv
  change (∫ t in (0 : ℝ)..1, F (g t) * deriv g t) = _
  calc
    _ = (2 * Real.pi) • ∫ t in (0 : ℝ)..1, f (2 * Real.pi * t) := by
      rw [← intervalIntegral.integral_smul]
      apply intervalIntegral.integral_congr
      intro t _
      change F (g t) * deriv g t = (2 * Real.pi) • f (2 * Real.pi * t)
      rw [hg]
      simp only [f, g, Complex.real_smul, smul_eq_mul]
      ring
    _ = _ := by
      rw [intervalIntegral.smul_integral_comp_mul_left, mul_zero, mul_one]
      rfl

private theorem holomorphic_curveIntegral_homotopy
    {a b c d : ℂ} {γ : Path a b} {γR : Path c d}
    (φ : γ.toContinuousMap.Homotopy γR.toContinuousMap) (F : ℂ → ℂ) (E : Set ℂ)
    (hDiff : DifferentiableOn ℂ F E) (hContinuous : ContinuousOn F (closure E))
    (hInside : ∀ s ∈ Ioo (0 : I) 1, ∀ t ∈ Ioo (0 : I) 1, φ (s, t) ∈ E)
    (hHsmooth : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ => Set.IccExtend zero_le_one (φ.extend xy.1) xy.2)
      (Icc 0 1)) :
    curveIntegral (fun z => ContinuousLinearMap.mul ℂ ℂ (F z)) γ +
      curveIntegral (fun z => ContinuousLinearMap.mul ℂ ℂ (F z)) (φ.evalAt 1) =
    curveIntegral (fun z => ContinuousLinearMap.mul ℂ ℂ (F z)) γR +
      curveIntegral (fun z => ContinuousLinearMap.mul ℂ ℂ (F z)) (φ.evalAt 0) := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  let ω (z : ℂ) := L (F z)
  let D (z : ℂ) := fderivWithin ℂ F E z
  let dω (z : ℂ) := (L.comp (D z)).restrictScalars ℝ
  have hDerivative (z : ℂ) (hz : z ∈ E) :
      HasFDerivWithinAt ω (dω z) E z := by
    have hMulMap : HasFDerivAt (fun w : ℂ => L w) L (F z) := L.hasFDerivAt
    have hComplex : HasFDerivWithinAt ω (L.comp (D z)) E z :=
      hMulMap.comp_hasFDerivWithinAt z (hDiff z hz).hasFDerivWithinAt
    exact hComplex.restrictScalars ℝ
  have hSymmetric (z u v : ℂ) : dω z u v = dω z v u := by
    have hLinear (w : ℂ) : D z w = w * D z 1 := by
      conv_lhs => rw [← mul_one w]
      exact (D z).map_smul w 1
    change D z u * v = D z v * u
    rw [hLinear u, hLinear v]
    ring
  exact φ.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt
    hInside hDerivative (L.continuous.comp_continuousOn hContinuous)
    (fun z _ u _ v _ => hSymmetric z u v) hHsmooth

private theorem continuous_contour_rectangle
    (H : ℝ × ℝ → ℂ) (F : ℂ → ℂ) (E : Set ℂ)
    (hH : ContDiff ℝ 2 H) (hSides : ∀ s : ℝ, H (s, 1) = H (s, 0))
    (hInside : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, H (s, t) ∈ E)
    (hDiff : DifferentiableOn ℂ F E) (hContinuous : ContinuousOn F (closure E)) :
    (∫ t in (0 : ℝ)..1, F (H (0, t)) * deriv (fun u : ℝ => H (0, u)) t) =
      ∫ t in (0 : ℝ)..1, F (H (1, t)) * deriv (fun u : ℝ => H (1, u)) t := by
  have hHorizSmooth (s : ℝ) : ContDiff ℝ 2 (fun t : ℝ => H (s, t)) :=
    hH.comp (contDiff_const.prodMk contDiff_id)
  let horizontal (s : ℝ) : Path (H (s, 0)) (H (s, 0)) :=
    { toFun := fun t => H (s, t)
      continuous_toFun := (hHorizSmooth s).continuous.comp continuous_subtypeVal
      source' := rfl
      target' := hSides s }
  let φ : (horizontal 0).toContinuousMap.Homotopy (horizontal 1).toContinuousMap :=
    { toFun := fun v => H (v.1, v.2)
      continuous_toFun := hH.continuous.comp
        ((continuous_subtypeVal.comp continuous_fst).prodMk
          (continuous_subtypeVal.comp continuous_snd))
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }
  have hφinside : ∀ s ∈ Ioo (0 : I) 1, ∀ t ∈ Ioo (0 : I) 1, φ (s, t) ∈ E :=
    fun s hs t ht => hInside s ⟨hs.1, hs.2⟩ t ⟨ht.1, ht.2⟩
  have hφsmooth : ContDiffOn ℝ 2
      (fun xy : ℝ × ℝ => Set.IccExtend zero_le_one (φ.extend xy.1) xy.2) (Icc 0 1) :=
    hH.contDiffOn.congr fun xy hxy => by
      have hx : xy.1 ∈ I := ⟨hxy.1.1, hxy.2.1⟩
      have hy : xy.2 ∈ I := ⟨hxy.1.2, hxy.2.2⟩
      calc
        _ = φ.extend xy.1 ⟨xy.2, hy⟩ := Set.IccExtend_of_mem _ _ hy
        _ = φ (⟨xy.1, hx⟩, ⟨xy.2, hy⟩) := φ.extend_apply_of_mem_I hx _
        _ = H xy := rfl
  have hIntegral := holomorphic_curveIntegral_homotopy φ F E
    hDiff hContinuous hφinside hφsmooth
  let side (s : ℝ) := H (s, 0)
  have hSideDiff : Differentiable ℝ side :=
    (hH.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num)
  have hSide₁ := curveIntegral_mul_eq_parametric F (φ.evalAt 1) side
    (fun s => hSides s) hSideDiff
  have hSide₀ := curveIntegral_mul_eq_parametric F (φ.evalAt 0) side
    (fun _ => rfl) hSideDiff
  rw [hSide₁, hSide₀] at hIntegral
  have hEq := add_right_cancel hIntegral
  calc
    _ = curveIntegral (fun z => ContinuousLinearMap.mul ℂ ℂ (F z)) (horizontal 0) :=
      (curveIntegral_mul_eq_parametric F (horizontal 0) (fun u => H (0, u))
        (fun _ => rfl) ((hHorizSmooth 0).differentiable (by norm_num))).symm
    _ = curveIntegral (fun z => ContinuousLinearMap.mul ℂ ℂ (F z)) (horizontal 1) := hEq
    _ = _ := curveIntegral_mul_eq_parametric F (horizontal 1) (fun u => H (1, u))
      (fun _ => rfl) ((hHorizSmooth 1).differentiable (by norm_num))

/-- A holomorphic contour integrand with a continuous boundary trace has the same
integral on the polar body boundary as on any strictly enclosing circle. -/
theorem star_body_contour_eq_circle (r : ℝ → ℝ) (R : ℝ) (F : ℂ → ℂ)
    (hSmooth : ContDiff ℝ 2 r) (hPeriodic : Function.Periodic r 1)
    (hEncloses : ∀ t ∈ Icc (0 : ℝ) 1, r t < R)
    (hDiff : DifferentiableOn ℂ F (starBodyExterior r))
    (hContinuous : ContinuousOn F (closure (starBodyExterior r))) :
    (∫ t in (0 : ℝ)..1, F (starBodyCurve r t) * deriv (starBodyCurve r) t) =
      ∮ z in C(0, R), F z := by
  let H (s t : ℝ) : ℂ := circleMap 0 ((1 - s) * r t + s * R) (2 * Real.pi * t)
  let G (t : ℝ) : ℂ := circleMap 0 R (2 * Real.pi * t)
  have hH : ContDiff ℝ 2 (fun v : ℝ × ℝ => H v.1 v.2) := by
    have hRadius : ContDiff ℝ 2 (fun v : ℝ × ℝ => (1 - v.1) * r v.2 + v.1 * R) :=
      ((contDiff_const.sub contDiff_fst).mul (hSmooth.comp contDiff_snd)).add
        (contDiff_fst.mul contDiff_const)
    have hAngle : ContDiff ℝ 2 (fun v : ℝ × ℝ => 2 * Real.pi * v.2) :=
      contDiff_const.mul contDiff_snd
    simp only [H, circleMap_zero]
    exact (Complex.ofRealCLM.contDiff.comp hRadius).mul
      ((Complex.ofRealCLM.contDiff.comp hAngle).mul contDiff_const).cexp
  have hLoopRadius : r 1 = r 0 := by simpa using hPeriodic 0
  have hAngleClosed (d : ℝ) : circleMap 0 d (2 * Real.pi) = circleMap 0 d 0 := by
    simpa using periodic_circleMap 0 d 0
  have hSides (s : ℝ) : H s 1 = H s 0 := by
    simpa only [H, hLoopRadius, mul_one, mul_zero] using hAngleClosed ((1 - s) * r 0 + s * R)
  have hH₀ (t : ℝ) : H 0 t = starBodyCurve r t := by simp [H, starBodyCurve]
  have hH₁ (t : ℝ) : H 1 t = G t := by simp [H, G]
  have hInside (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      H s t ∈ starBodyExterior r := by
    have ht' := Ioo_subset_Icc_self ht
    have hStrict := mul_pos hs.1 (sub_pos.mpr (hEncloses t ht'))
    refine ⟨t, ht', (1 - s) * r t + s * R, ?_, rfl⟩
    linarith only [hStrict]
  have hEq := continuous_contour_rectangle (fun v => H v.1 v.2) F (starBodyExterior r)
    hH hSides hInside hDiff hContinuous
  change (∫ t in (0 : ℝ)..1, F (H 0 t) * deriv (H 0) t) =
    ∫ t in (0 : ℝ)..1, F (H 1 t) * deriv (H 1) t at hEq
  rw [funext hH₀, funext hH₁] at hEq
  exact hEq.trans (unit_parameter_circle_integral F R)

/-- The actual pressure force on the smooth star-shaped body is `F_x+iF_y = −iρUΓ`
with counterclockwise-positive circulation. Analyticity is needed in the exterior;
continuity on its closure suffices at the body surface. -/
theorem star_body_kutta_joukowski_pressure_force
    (r : ℝ → ℝ) (R ρ U Γ pInf : ℝ) (W : ℂ → ℂ) (p : ℂ → ℝ)
    (hPositive : ∀ t ∈ Icc (0 : ℝ) 1, 0 < r t)
    (hSmooth : ContDiff ℝ 2 r) (hPeriodic : Function.Periodic r 1)
    (hEncloses : ∀ t ∈ Icc (0 : ℝ) 1, r t < R)
    (hDiff : DifferentiableOn ℂ W (starBodyExterior r))
    (hContinuous : ContinuousOn W (closure (starBodyExterior r)))
    (hTail : (fun z => W z - (U + Γ / (2 * Real.pi * Complex.I * z))) =O[cobounded ℂ]
      fun z => (z ^ 2)⁻¹)
    (hStream : ∀ t ∈ Icc (0 : ℝ) 1,
      (W (starBodyCurve r t) * deriv (starBodyCurve r) t).im = 0)
    (hBernoulli : ∀ t ∈ Icc (0 : ℝ) 1,
      p (starBodyCurve r t) = pInf + ρ / 2 * (U ^ 2 - ‖W (starBodyCurve r t)‖ ^ 2)) :
    pressureForceOnContour p (starBodyCurve r) (deriv (starBodyCurve r)) 0 1 =
      -Complex.I * (ρ * U * Γ) := by
  let γ := starBodyCurve r
  have hR : 0 < R :=
    (hPositive 0 (by norm_num)).trans (hEncloses 0 (by norm_num))
  have hSmoothγ : ContDiff ℝ 2 γ := starBodyCurve_smooth r hSmooth
  have hDeriv : ∀ t : ℝ, HasDerivAt γ (deriv γ t) t :=
    fun t => (hSmoothγ.differentiable (by norm_num) t).hasDerivAt
  have hWi : IntervalIntegrable (fun t => W (γ t) ^ 2 * deriv γ t) volume 0 1 := by
    have hBoundary : MapsTo γ (Icc (0 : ℝ) 1) (closure (starBodyExterior r)) :=
      fun _ ht => starBodyCurve_mem_closure r ht
    have hWTrace := hContinuous.comp hSmoothγ.continuous.continuousOn hBoundary
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (hWTrace.pow 2).mul (hSmoothγ.continuous_deriv (by norm_num)).continuousOn
  have hForce := blasius_contour (s := ∅) (ρ := ρ) (U := U) (pInf := pInf)
    (a := 0) (b := 1) (γ := γ) (γ' := deriv γ) (W := W) (p := p)
    zero_le_one Set.countable_empty (starBodyCurve_closed r hPeriodic).symm
    hSmoothγ.continuous.continuousOn (fun t _ => hDeriv t)
    ((hSmoothγ.continuous_deriv (by norm_num)).intervalIntegrable 0 1)
    hWi (fun t ht => hStream t (Ioo_subset_Icc_self ht.1)) hBernoulli
  have hContour := star_body_contour_eq_circle r R (fun z => W z ^ 2)
    hSmooth hPeriodic hEncloses (hDiff.pow 2) (hContinuous.pow 2)
  have hFar := circleIntegral_sq_eq hR
    (hDiff.mono (starBodyExterior_contains_circle_exterior r R hEncloses)) hTail
  change pressureForceOnContour p γ (deriv γ) 0 1 = _
  rw [hForce, blasiusContourForce]
  change conj (Complex.I * ρ / 2 * (∫ t in (0 : ℝ)..1, W (starBodyCurve r t) ^ 2 *
    deriv (starBodyCurve r) t)) = _
  rw [hContour, hFar]
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

end Coelestis.ContinuumMechanics
