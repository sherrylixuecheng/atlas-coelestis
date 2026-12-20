import Coelestis.Electromagnetism.KirchhoffScreenFresnel

/-!
# EL-10 · Trace bounds for the five non-screen faces in Kirchhoff's box integral

For a real wavenumber and a complex scalar field, take the outgoing kernel
`G(y) = exp(ik|y|)/(4π|y|)` with the convention of EL-61 and EL-64. A face
at positive coordinate distance `d` from the observation point contributes
at most the integral of `|∂ᵢu| + (|k| + 1/d)|u|` divided by `4πd`.
The five-face estimate uses each face's actual coordinate distance.

The face estimate needs a globally `C²` field, as in the existing finite-box
representation. The field-versus-screen estimate additionally needs the
homogeneous Helmholtz equation on the closed box and an interior observation
point. It controls the contribution of the omitted faces at finite size.
An infinite screen still requires decay or radiation estimates, and replacing
the exact screen traces by aperture data still requires their deviation bound.
Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Set
open scoped Topology

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Trace-size contribution of a rectangle in the coordinate plane `xᵢ = c`.
The positive separation hypothesis belongs to its use as an upper bound. -/
noncomputable def kirchhoffFaceTraceBound (k : ℝ) (u : E3 → ℂ) (x₀ : E3)
    (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ) : ℝ :=
  let d := |c - x₀ i|
  (∫ w in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
    let y : E3 := WithLp.toLp 2 (Fin.insertNth i c w)
    ‖kirchhoffPartial3 u i y‖ + (|k| + 1 / d) * ‖u y‖) / (4 * Real.pi * d)

private theorem green_trace_norms (k : ℝ) (x₀ y : E3) (i : Fin 3) (hne : y ≠ x₀) :
    let r := ‖y - x₀‖
    ‖kirchhoffGreen3 k (y - x₀)‖ = 1 / (4 * Real.pi * r) ∧
    ‖kirchhoffPartial3 (fun p => kirchhoffGreen3 k (p - x₀)) i y‖ ≤
      (|k| + 1 / r) / (4 * Real.pi * r) := by
  dsimp
  let r := ‖y - x₀‖
  let e : E3 := EuclideanSpace.single i (1 : ℝ)
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hπ : 0 < 4 * Real.pi := by positivity
  let E : ℂ := Complex.exp (Complex.I * k * r)
  have hE : ‖E‖ = 1 := by
    unfold E
    rw [show Complex.I * (k : ℂ) * (r : ℂ) = ((k * r : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hG : ‖kirchhoffGreen3 k (y - x₀)‖ = 1 / (4 * Real.pi * r) := by
    change ‖E / (4 * (Real.pi : ℂ) * (r : ℂ))‖ = _
    rw [norm_div, hE]
    rw [show 4 * (Real.pi : ℂ) * (r : ℂ) = ((4 * Real.pi * r : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hπ.le hr.le)]
  refine ⟨hG, ?_⟩
  let R : E3 → ℝ := fun p => ‖p - x₀‖
  let D := fderiv ℝ R y
  have hLip : LipschitzWith 1 R := by
    have hSub : LipschitzWith 1 (fun p : E3 => p - x₀) := by
      refine LipschitzWith.of_dist_le_mul fun p q => ?_
      simp [dist_eq_norm, sub_sub_sub_cancel_right]
    change LipschitzWith 1 (norm ∘ fun p : E3 => p - x₀)
    simpa only [one_mul] using lipschitzWith_one_norm.comp hSub
  have hDn : ‖D‖ ≤ 1 := by simpa [D] using norm_fderiv_le_of_lipschitz ℝ (x₀ := y) hLip
  have hDe : ‖D e‖ ≤ 1 := (D.le_opNorm e).trans (by
    simpa [e, EuclideanSpace.orthonormal_single.norm_eq_one] using hDn)
  have hNorm : ContDiffAt ℝ 1 (norm : E3 → ℝ) (y - x₀) :=
    contDiffAt_norm ℝ (sub_ne_zero.mpr hne)
  have hDiff : DifferentiableAt ℝ R y :=
    hNorm.differentiableAt_one.comp y (differentiableAt_id.sub_const _)
  let L := 4 * (Real.pi : ℂ)
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hLC : L ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hRadial : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * k * (t : ℂ)) /
      (L * (t : ℂ))) ((Complex.I * k - (r : ℂ)⁻¹) * (E / (L * (r : ℂ)))) r := by
    have hIdC := (hasDerivAt_id r).ofReal_comp
    have hNum := (hIdC.const_mul (Complex.I * k)).cexp
    have hDen := hIdC.const_mul L
    convert hNum.div hDen (mul_ne_zero hLC hrC) using 1
    · rfl
    · simp only [id_eq, Complex.ofReal_one, mul_one]
      change _ = (E * (Complex.I * (k : ℂ)) * (L * (r : ℂ)) - E * L) /
        (L * (r : ℂ)) ^ 2
      field_simp
  have hOuter := hRadial.hasFDerivAt
  have hGrad := hOuter.comp y hDiff.hasFDerivAt
  have hAlong : kirchhoffPartial3 (fun p => kirchhoffGreen3 k (p - x₀)) i y =
      D e • ((Complex.I * k - (r : ℂ)⁻¹) * kirchhoffGreen3 k (y - x₀)) := by
    change fderiv ℝ ((fun t : ℝ => Complex.exp (Complex.I * k * (t : ℂ)) / (L * (t : ℂ)))
      ∘ R) y e = _
    rw [hGrad.fderiv]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    rfl
  rw [hAlong, norm_smul, norm_mul, hG, mul_comm ‖D e‖]
  have hTerm : ‖Complex.I * (k : ℂ) - (r : ℂ)⁻¹‖ ≤ |k| + 1 / r := by
    refine (norm_sub_le _ _).trans ?_
    simp [norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, one_div]
  calc
    _ ≤ ((|k| + 1 / r) * (1 / (4 * Real.pi * r))) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hTerm (by positivity)) hDe (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- A single face contribution is controlled by the traces on that face. -/
theorem norm_kirchhoffBoxFace_le_traceBound (k : ℝ) (u : E3 → ℂ) (x₀ : E3)
    (a b : Fin 3 → ℝ) (i : Fin 3) (c : ℝ)
    (hu : ContDiff ℝ 2 u) (hSep : c ≠ x₀ i) :
    ‖kirchhoffBoxFace k u x₀ a b i c‖ ≤ kirchhoffFaceTraceBound k u x₀ a b i c := by
  let d := |c - x₀ i|
  have hd : 0 < d := abs_pos.mpr (sub_ne_zero.mpr hSep)
  let Y (w : Fin 2 → ℝ) : E3 := WithLp.toLp 2 (Fin.insertNth i c w)
  let S := Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  let M (w : Fin 2 → ℝ) :=
    ‖kirchhoffPartial3 u i (Y w)‖ + (|k| + 1 / d) * ‖u (Y w)‖
  have hY : Continuous Y := by
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
      (continuous_const.finInsertNth i continuous_id)
  have hPartial : Continuous (kirchhoffPartial3 u i) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).continuous).clm_apply continuous_const
  have hM : IntegrableOn M S := ContinuousOn.integrableOn_compact isCompact_Icc
    (((hPartial.comp hY).norm.add ((hu.continuous.comp hY).norm.const_mul _)).continuousOn)
  have hden : 0 < 4 * Real.pi * d := by positivity
  unfold kirchhoffBoxFace kirchhoffFaceTraceBound
  change ‖∫ w in S, kirchhoffGreenFlux3 (fun y => kirchhoffGreen3 k (y - x₀)) u i (Y w)‖ ≤
    (∫ w in S, M w) / (4 * Real.pi * d)
  rw [div_eq_mul_inv, mul_comm, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hM.const_mul _)
  filter_upwards with w
  let y := Y w
  let r := ‖y - x₀‖
  have hdr : d ≤ r := by
    have hc : y i = c := by simp [y, Y]
    simpa [d, r, hc] using (PiLp.norm_apply_le (y - x₀) i)
  have hr : 0 < r := hd.trans_le hdr
  have hne : y ≠ x₀ := sub_ne_zero.mp (norm_pos_iff.mp hr)
  obtain ⟨hG, hG'⟩ := green_trace_norms k x₀ y i hne
  have hCoeff : 1 / (4 * Real.pi * r) ≤ 1 / (4 * Real.pi * d) :=
    one_div_le_one_div_of_le hden (by gcongr)
  have hInv : 1 / r ≤ 1 / d := one_div_le_one_div_of_le hd hdr
  have hCoeff' : (|k| + 1 / r) / (4 * Real.pi * r) ≤
      (|k| + 1 / d) / (4 * Real.pi * d) := by
    rw [div_eq_mul_one_div (|k| + 1 / r), div_eq_mul_one_div (|k| + 1 / d)]
    exact mul_le_mul (add_le_add_right hInv _) hCoeff (by positivity) (by positivity)
  calc
    _ ≤ ‖kirchhoffGreen3 k (y - x₀)‖ * ‖kirchhoffPartial3 u i y‖ +
        ‖u y‖ * ‖kirchhoffPartial3 (fun p => kirchhoffGreen3 k (p - x₀)) i y‖ := by
      simpa only [kirchhoffGreenFlux3, norm_mul] using
        (norm_sub_le (kirchhoffGreen3 k (y - x₀) * kirchhoffPartial3 u i y)
          (u y * kirchhoffPartial3 (fun p => kirchhoffGreen3 k (p - x₀)) i y))
    _ ≤ (1 / (4 * Real.pi * d)) * ‖kirchhoffPartial3 u i y‖ +
        ‖u y‖ * ((|k| + 1 / d) / (4 * Real.pi * d)) := by
      rw [hG]
      exact add_le_add (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hG'.trans hCoeff') (norm_nonneg _))
    _ = _ := by
      change _ = (4 * Real.pi * d)⁻¹ * (‖kirchhoffPartial3 u i y‖ + (|k| + 1 / d) * ‖u y‖)
      ring

/-- With the exact screen traces, the field-versus-screen discrepancy is bounded by
the five omitted faces' trace integrals for a Helmholtz field on the box. -/
theorem kirchhoff_box_screen_error_le_traceBound (k z : ℝ) (hz : 0 < z)
    (u : E3 → ℂ) (x : ScreenPlane) (a b : Fin 3 → ℝ) (hu : ContDiff ℝ 2 u)
    (hx0 : a 0 < x 0 ∧ x 0 < b 0) (hx1 : a 1 < x 1 ∧ x 1 < b 1) (hzb : a 2 + z < b 2)
    (hHelmholtz : ∀ y : E3, (∀ i, y i ∈ Icc (a i) (b i)) →
      kirchhoffLaplacian3 u y + (k : ℂ) ^ 2 * u y = 0) :
    let x₀ := screenPoint3 (a 2 + z) x
    let T := kirchhoffFaceTraceBound k u x₀ a b
    ‖u x₀ - kirchhoffField k z (screenRect a b) (fun r => u (screenPoint3 (a 2) r))
      (fun r => kirchhoffPartial3 u 2 (screenPoint3 (a 2) r)) x‖ ≤
      (T 0 (b 0) + T 0 (a 0)) + (T 1 (b 1) + T 1 (a 1)) + T 2 (b 2) := by
  dsimp
  let x₀ := screenPoint3 (a 2 + z) x
  let F := kirchhoffBoxFace k u x₀ a b
  let T := kirchhoffFaceTraceBound k u x₀ a b
  have h₀ : x₀ 0 = x 0 := rfl
  have h₁ : x₀ 1 = x 1 := rfl
  have h₂ : x₀ 2 = a 2 + z := rfl
  have hBound (i c) (hc : c ≠ x₀ i) : ‖F i c‖ ≤ T i c :=
    norm_kirchhoffBoxFace_le_traceBound k u x₀ a b i c hu hc
  have hRep := kirchhoff_box_screen_representation k z hz u x a b hu hx0 hx1 hzb hHelmholtz
  rw [hRep, add_sub_cancel_left]
  change ‖(F 0 (b 0) - F 0 (a 0)) + (F 1 (b 1) - F 1 (a 1)) + F 2 (b 2)‖ ≤ _
  have hLeft : ‖F 0 (b 0) - F 0 (a 0)‖ ≤ T 0 (b 0) + T 0 (a 0) :=
    (norm_sub_le _ _).trans <| add_le_add (hBound _ _ (by rw [h₀]; exact hx0.2.ne'))
      (hBound _ _ (by rw [h₀]; exact hx0.1.ne))
  have hRight : ‖F 1 (b 1) - F 1 (a 1)‖ ≤ T 1 (b 1) + T 1 (a 1) :=
    (norm_sub_le _ _).trans <| add_le_add (hBound _ _ (by rw [h₁]; exact hx1.2.ne'))
      (hBound _ _ (by rw [h₁]; exact hx1.1.ne))
  exact (norm_add_le _ _).trans <|
    add_le_add ((norm_add_le _ _).trans (add_le_add hLeft hRight))
      (hBound _ _ (by rw [h₂]; exact hzb.ne'))

end Coelestis.Electromagnetism
