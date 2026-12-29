import CoelestisStatements.QuantumFieldTheory.CircleSignedGaugeCancellation

/-! Signed and absolute weights on the same sine orbit, and signed
insertion for the action by actual circle rotations. -/

set_option autoImplicit false
open MeasureTheory Set

namespace Coelestis.QuantumFieldTheory

example :
    (∫ t in (-(Real.pi / 2))..(Real.pi / 2 + Real.pi),
      deriv Real.sin t * (fun _ : ℝ => (1 : ℝ)) (Real.sin t)) = 0 ∧
    (∫ t in (-(Real.pi / 2))..(Real.pi / 2 + Real.pi),
      |deriv Real.sin t| * (fun _ : ℝ => (1 : ℝ)) (Real.sin t)) = 4 := by
  constructor
  · rw [show Real.pi / 2 + Real.pi = -(Real.pi / 2) + 2 * Real.pi by ring]
    exact circle_signed_jacobian_period_integral_zero Real.sin (fun _ => 1)
      Real.contDiff_sin continuous_const (2 * Real.pi) (-(Real.pi / 2)) Real.sin_periodic
  · rw [gribov_two_copy Real.sin Real.contDiff_sin (fun _ => 1) continuous_const
      (-(Real.pi / 2)) (Real.pi / 2) (Real.pi / 2 + Real.pi)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by rw [Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_two])
      (fun t ht => by rw [Real.deriv_sin]; exact Real.cos_nonneg_of_mem_Icc ht)
      (fun t ht => by
        rw [Real.deriv_sin]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))]
    simp [Real.sin_neg, Real.sin_pi_div_two]
    norm_num

local instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private noncomputable def rotate (t : ℝ) : AddCircle (2 * Real.pi) ≃ᵐ AddCircle (2 * Real.pi) :=
  MeasurableEquiv.addRight (t : AddCircle (2 * Real.pi))

private noncomputable def sineSlice : AddCircle (2 * Real.pi) → ℝ := Real.sin_periodic.lift

private noncomputable def cosineSlice : AddCircle (2 * Real.pi) → ℝ := Real.cos_periodic.lift

private theorem sine_orbit (x : ℝ) :
    (fun t => sineSlice (rotate t (x : AddCircle (2 * Real.pi)))) =
      fun t => Real.sin (x + t) := by
  funext t
  change sineSlice ((x : AddCircle (2 * Real.pi)) + (t : AddCircle (2 * Real.pi))) = _
  rw [← AddCircle.coe_add] <;> rfl

private theorem signed_sine_det (x : AddCircle (2 * Real.pi)) :
    circleSignedFPDet rotate sineSlice x = cosineSlice x := by
  induction x using QuotientAddGroup.induction_on with
  | H x₀ =>
    unfold circleSignedFPDet
    rw [sine_orbit]
    have h := ((hasDerivAt_id (0 : ℝ)).const_add x₀).sin
    simpa [cosineSlice] using h.deriv

example : ∫ x : AddCircle (2 * Real.pi), circleSignedFPDet rotate sineSlice x = 0 := by
  letI : IsProbabilityMeasure (circleHaar (2 * Real.pi)) :=
    circleHaar_isProbability _ Real.two_pi_pos
  have hInt : Integrable (fun p : AddCircle (2 * Real.pi) × ℝ =>
      (fun _ => (1 : ℝ)) p.1 * (circleSignedFPDet rotate sineSlice (rotate p.2 p.1) *
        (fun _ => (1 : ℝ)) (sineSlice (rotate p.2 p.1)))) (volume.prod (circleHaar (2 * Real.pi))) := by
    simp only [one_mul, mul_one, signed_sine_det]
    have hCos : Continuous cosineSlice := continuous_coinduced_dom.mpr Real.continuous_cos
    have hRotate : Continuous (fun p : AddCircle (2 * Real.pi) × ℝ => rotate p.2 p.1) :=
      continuous_fst.add ((AddCircle.continuous_mk' (2 * Real.pi)).comp continuous_snd)
    refine Integrable.of_bound (hCos.comp hRotate).aestronglyMeasurable 1 ?_
    filter_upwards [] with p
    generalize hx : rotate p.2 p.1 = x
    induction x using QuotientAddGroup.induction_on with
    | H x₀ => simpa [Real.norm_eq_abs, cosineSlice] using Real.abs_cos_le_one x₀
  have h := circle_signed_faddeev_popov_insertion_zero volume (2 * Real.pi) Real.two_pi_pos rotate
    (fun s t x => by
      show x + ((s + t : ℝ) : AddCircle (2 * Real.pi)) = x + (t : AddCircle (2 * Real.pi)) +
        (s : AddCircle (2 * Real.pi))
      rw [AddCircle.coe_add]
      abel)
    (fun t x => by
      show x + ((t + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = x + (t : AddCircle (2 * Real.pi))
      rw [AddCircle.coe_add_period])
    (fun t => measurePreserving_add_right volume (t : AddCircle (2 * Real.pi)))
    (fun _ => 1) (fun _ _ => rfl) sineSlice
    (fun x => by
      induction x using QuotientAddGroup.induction_on with
      | H x₀ =>
        rw [sine_orbit]
        exact Real.contDiff_sin.comp (contDiff_const.add contDiff_id))
    (fun _ => 1) continuous_const hInt
  simpa using h

end Coelestis.QuantumFieldTheory
