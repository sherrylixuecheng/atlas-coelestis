import Coelestis.GeneralRelativity.GravitationalRedshiftShapiro
import Coelestis.GeneralRelativity.KillingOrbits

/-!
# GR-20 · Exact radial Schwarzschild radar echo

In units `G = c = 1`, the radial null coordinate-time primitive in the Schwarzschild
exterior is `r + 2M log(r - 2M)`. The travel-time identity follows from the actual metric
null condition with fixed angular position and a chosen radial direction.

An emitting and receiving static observer at outer radius `rOuter` exchanges a signal
with a reflector at inner radius `rInner > 2M`. The incoming and outgoing legs are
constructed in affine coordinates with unit radial speed magnitude and meet at the same
reflection event. The return time is measured by the static outer observer's proper
clock. The result is for radial propagation.

Catalogue id: GR-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set

namespace Coelestis.GeneralRelativity

/-- A primitive of the inverse Schwarzschild lapse on the exterior. -/
noncomputable def schwarzschildRadialTimePrimitive (M r : ℝ) : ℝ :=
  r + 2 * M * Real.log (r - 2 * M)

private theorem radial_time_primitive_derivative {M x : ℝ} (hM : 0 < M) (hx : 2 * M < x) :
    HasDerivAt (schwarzschildRadialTimePrimitive M) (1 - 2 * M / x)⁻¹ x := by
  have hx0 : 0 < x := by linarith
  have hgap : 0 < x - 2 * M := sub_pos.mpr hx
  have hLog := ((hasDerivAt_id' x).sub_const (2 * M)).log hgap.ne'
  refine ((hasDerivAt_id' x).add (hLog.const_mul (2 * M))).congr_deriv ?_
  rw [one_sub_div hx0.ne', inv_div]
  field_simp [hx0.ne', hgap.ne'] <;> ring

/-- Exact coordinate-time difference along a monotone future radial exterior null segment.
Here `σ = 1` means outward and `σ = -1` means inward. -/
theorem schwarzschild_radial_null_coordinate_travel_time {M l r σ : ℝ}
    (hM : 0 < M) (hInterval : l < r) (hDirection : σ ^ 2 = 1)
    (q v : ℝ → Fin 4 → ℝ)
    (hExterior : ∀ s ∈ Icc l r, q s ∈ Lightlike.schU M)
    (hVelocity : ∀ s ∈ Icc l r, HasDerivAt q (v s) s)
    (hRadial : ∀ s ∈ Icc l r, v s 2 = 0 ∧ v s 3 = 0)
    (hFuture : ∀ s ∈ Icc l r, 0 ≤ v s 0)
    (hSense : ∀ s ∈ Icc l r, 0 ≤ σ * v s 1)
    (hNull : ∀ s ∈ Icc l r, ∑ i, ∑ j, Lightlike.schMetric M (q s) i j * v s i * v s j = 0) :
    q r 0 - q l 0 =
      σ * (schwarzschildRadialTimePrimitive M (q r 1) -
        schwarzschildRadialTimePrimitive M (q l 1)) := by
  let T := schwarzschildRadialTimePrimitive M
  let elapsed (s : ℝ) := q s 0 - q l 0
  let optical (s : ℝ) := σ * (T (q s 1) - T (q l 1))
  have hElapsed (s : ℝ) (hs : s ∈ Icc l r) : HasDerivAt elapsed (v s 0) s :=
    ((hasDerivAt_pi.mp (hVelocity s hs)) 0).sub_const _
  have hOptical (s : ℝ) (hs : s ∈ Icc l r) : HasDerivAt optical (v s 0) s := by
    let f := 1 - 2 * M / q s 1
    have hExt : 2 * M < q s 1 := (hExterior s hs).1
    have hPos : 0 < q s 1 := by linarith
    have hF : 0 < f := sub_pos.mpr ((div_lt_one hPos).mpr hExt)
    obtain ⟨hPolar, hAzimuth⟩ := hRadial s hs
    have hMetric : -f * (v s 0) ^ 2 + f⁻¹ * (v s 1) ^ 2 = 0 := by
      calc
        _ = ∑ i, ∑ j, Lightlike.schMetric M (q s) i j * v s i * v s j := by
          simp [Lightlike.schMetric, Lightlike.schD, Matrix.diagonal_apply, Fin.sum_univ_four,
            hPolar, hAzimuth, f] <;> ring
        _ = 0 := hNull s hs
    have hSq : (σ * v s 1) ^ 2 = (f * v s 0) ^ 2 := by
      rw [mul_pow, hDirection, one_mul, mul_pow]
      field_simp [hF.ne'] at hMetric
      linear_combination hMetric
    have hEq : σ * v s 1 = f * v s 0 := le_antisymm
      ((sq_le_sq₀ (hSense s hs) (mul_nonneg hF.le (hFuture s hs))).mp hSq.le)
      ((sq_le_sq₀ (mul_nonneg hF.le (hFuture s hs)) (hSense s hs)).mp hSq.ge)
    have hTd := (radial_time_primitive_derivative hM hExt).comp s
      ((hasDerivAt_pi.mp (hVelocity s hs)) 1)
    refine ((hTd.sub_const (T (q l 1))).const_mul σ).congr_deriv ?_
    change σ * (f⁻¹ * v s 1) = v s 0
    calc
      _ = f⁻¹ * (σ * v s 1) := by ring
      _ = _ := by rw [hEq, ← mul_assoc, inv_mul_cancel₀ hF.ne', one_mul]
  have hSame := eq_of_derivWithin_eq
    (fun s hs => (hElapsed s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hOptical s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hs' := mem_Icc_of_Ico hs
      have hUnique := uniqueDiffOn_Icc hInterval s hs'
      rw [(hElapsed s hs').hasDerivWithinAt.derivWithin hUnique,
        (hOptical s hs').hasDerivWithinAt.derivWithin hUnique])
    (show elapsed l = optical l by simp [elapsed, optical])
  exact hSame r (right_mem_Icc.mpr hInterval.le)

/-- A radial, future-directed, affinely parametrized null segment in the Schwarzschild exterior. -/
def SchwarzschildRadialNullSegment (M d : ℝ) (q v a : ℝ → Fin 4 → ℝ) : Prop :=
  ∀ s ∈ Icc 0 d,
    q s ∈ Lightlike.schU M ∧ HasDerivAt q (v s) s ∧
    (∀ j, HasDerivAt (fun t => v t j) (a s j) s) ∧
    IsLoweredGeodesicAt (Lightlike.schMetric M) (q s) (v s) (a s) ∧
    (∑ i, ∑ j, Lightlike.schMetric M (q s) i j * v s i * v s j = 0) ∧
    0 < v s 0 ∧ v s 2 = 0 ∧ v s 3 = 0

private theorem lowered_radial_schwarzschild {M : ℝ} (x w b : Fin 4 → ℝ)
    (hr : x 1 ≠ 0) (hf : 1 - 2 * M / x 1 ≠ 0)
    (hw₂ : w 2 = 0) (hw₃ : w 3 = 0) (hb₁ : b 1 = 0) (hb₂ : b 2 = 0) (hb₃ : b 3 = 0)
    (hTime : -(1 - 2 * M / x 1) * b 0 - (2 * M / x 1 ^ 2) * w 0 * w 1 = 0)
    (hRadial : (M / x 1 ^ 2) * w 0 ^ 2 -
        (M / x 1 ^ 2) / (1 - 2 * M / x 1) ^ 2 * w 1 ^ 2 = 0) :
    IsLoweredGeodesicAt (Lightlike.schMetric M) x w b := by
  have hPartial (i j k : Fin 4) :
      fderiv ℝ (fun y => Lightlike.schMetric M y j k) x (Pi.single i 1) =
        if j = k then Lightlike.schDD M i j x else 0 := by
    by_cases hjk : j = k
    · subst k
      simpa [Lightlike.schMetric, Matrix.diagonal_apply, Lightlike.pd] using
        Lightlike.pd_schD M hr hf i j
    · simp [Lightlike.schMetric, hjk]
  intro i
  simp only [metricChristoffelLower, hPartial]
  fin_cases i <;>
    simp [Fin.sum_univ_four, Lightlike.schMetric, Matrix.diagonal_apply, Lightlike.schD,
      Lightlike.schDD, hw₂, hw₃, hb₁, hb₂, hb₃] at * <;>
    ring_nf at hTime hRadial ⊢ <;> assumption

private theorem affine_radial_schwarzschild_model {M R σ tStart d : ℝ}
    (hM : 0 < M) (hσ : σ ^ 2 = 1)
    (hExterior : ∀ s ∈ Icc 0 d, 2 * M < R + σ * s) :
    let radius (s : ℝ) := R + σ * s
    let lapse (s : ℝ) := 1 - 2 * M / radius s
    let time (s : ℝ) := tStart + σ *
      (schwarzschildRadialTimePrimitive M (radius s) - schwarzschildRadialTimePrimitive M R)
    let q (s : ℝ) : Fin 4 → ℝ := ![time s, radius s, π / 2, 0]
    let v (s : ℝ) : Fin 4 → ℝ := ![(lapse s)⁻¹, σ, 0, 0]
    let a (s : ℝ) : Fin 4 → ℝ := ![-(2 * M / radius s ^ 2) * σ / lapse s ^ 2, 0, 0, 0]
    SchwarzschildRadialNullSegment M d q v a := by
  intro radius lapse time q v a s hs
  have hExt : 2 * M < radius s := hExterior s hs
  have hr : 0 < radius s := by linarith
  have hf : 0 < lapse s := sub_pos.mpr ((div_lt_one hr).mpr hExt)
  have hRadius : HasDerivAt radius σ s := by
    change HasDerivAt (fun t : ℝ => R + σ * t) σ s
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul σ).const_add R
  have hTime : HasDerivAt time (lapse s)⁻¹ s := by
    have hD := (radial_time_primitive_derivative hM hExt).comp s hRadius
    have hT := ((hD.sub_const (schwarzschildRadialTimePrimitive M R)).const_mul σ).const_add tStart
    refine hT.congr_deriv ?_
    change σ * ((lapse s)⁻¹ * σ) = (lapse s)⁻¹
    calc
      _ = (lapse s)⁻¹ * σ ^ 2 := by ring
      _ = _ := by rw [hσ, mul_one]
  have hLapseD : HasDerivAt lapse ((2 * M / radius s ^ 2) * σ) s := by
    have hDiv := (hasDerivAt_const s (2 * M)).div hRadius hr.ne'
    refine (hDiv.const_sub 1).congr_deriv ?_
    ring
  have hAccel : HasDerivAt (fun s => (lapse s)⁻¹) (-(2 * M / radius s ^ 2) * σ / lapse s ^ 2) s := by
    refine (hLapseD.inv hf.ne').congr_deriv ?_
    ring
  refine ⟨⟨hExt, by change 0 < π / 2; positivity, by change π / 2 < π; linarith [pi_pos]⟩,
    ?_, ?_, ?_, ?_, inv_pos.mpr hf, rfl, rfl⟩
  · apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact hTime
    · exact hRadius
    · exact hasDerivAt_const s _
    · exact hasDerivAt_const s _
  · intro j
    fin_cases j
    · exact hAccel
    · exact hasDerivAt_const s _
    · exact hasDerivAt_const s _
    · exact hasDerivAt_const s _
  · refine lowered_radial_schwarzschild (q s) (v s) (a s) hr.ne' hf.ne'
      rfl rfl rfl rfl rfl ?_ ?_
    · change -(lapse s) * (-(2 * M / radius s ^ 2) * σ / lapse s ^ 2) -
        (2 * M / radius s ^ 2) * (lapse s)⁻¹ * σ = 0
      field_simp [hr.ne', hf.ne'] <;> ring
    · change (M / radius s ^ 2) * ((lapse s)⁻¹) ^ 2 -
        (M / radius s ^ 2) / lapse s ^ 2 * σ ^ 2 = 0
      rw [hσ]
      field_simp [hr.ne', hf.ne'] <;> ring
  · calc
      _ = -(lapse s) * (lapse s)⁻¹ * (lapse s)⁻¹ + (lapse s)⁻¹ * σ * σ := by
        simp [q, v, Lightlike.schMetric, Lightlike.schD, Matrix.diagonal_apply,
          Fin.sum_univ_four, lapse]
      _ = -(lapse s) * ((lapse s)⁻¹) ^ 2 + (lapse s)⁻¹ * σ ^ 2 := by ring
      _ = 0 := by
        rw [hσ]
        field_simp [hf.ne'] <;> ring

/-- Along the static exterior observer's actual coordinate worldline, the metric proper-time
integral agrees with the static clock reading. -/
theorem schwarzschild_static_outer_observer_proper_time {M R : ℝ}
    (hM : 0 < M) (hR : 2 * M < R) (t₀ t₁ : ℝ) :
    let observer (t : ℝ) : Fin 4 → ℝ := ![t, R, π / 2, 0]
    let tangent : Fin 4 → ℝ := ![1, 0, 0, 0]
    let norm (t : ℝ) := ∑ i, ∑ j, Lightlike.schMetric M (observer t) i j * tangent i * tangent j
    (∀ t, observer t ∈ Lightlike.schU M ∧ HasDerivAt observer tangent t ∧
      norm t = -(1 - 2 * M / R) ∧ norm t < 0) ∧
    (∫ t in t₀..t₁, √(-norm t)) =
      staticProperTime (-(1 - 2 * M / R)) (t₁ - t₀) := by
  intro observer tangent norm
  have hPos : 0 < R := by linarith
  have hLapse : 0 < 1 - 2 * M / R := sub_pos.mpr ((div_lt_one hPos).mpr hR)
  have hNorm (t : ℝ) : norm t = -(1 - 2 * M / R) := by
    simp [norm, observer, tangent, Lightlike.schMetric, Lightlike.schD, Matrix.diagonal_apply,
      Fin.sum_univ_four]
  refine ⟨fun t => ⟨?_, ?_, hNorm t, ?_⟩, ?_⟩
  · change 2 * M < R ∧ 0 < π / 2 ∧ π / 2 < π
    exact ⟨hR, by positivity, by linarith [pi_pos]⟩
  · apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact hasDerivAt_id' t
    · exact hasDerivAt_const t _
    · exact hasDerivAt_const t _
    · exact hasDerivAt_const t _
  · exact (hNorm t).trans_lt (neg_lt_zero.mpr hLapse)
  · have hConst : (fun t : ℝ => √(-norm t)) = fun _ => √(1 - 2 * M / R) := by
      funext t
      rw [hNorm, neg_neg]
    rw [hConst]
    simp [staticProperTime, mul_comm]

/-- Exact round-trip Schwarzschild radar time with actual affine incoming and outgoing legs.
The elapsed proper time is read on the static clock at the outer radius. -/
theorem schwarzschild_radial_radar_echo {M rInner rOuter : ℝ}
    (hM : 0 < M) (hInner : 2 * M < rInner) (hRadii : rInner < rOuter) :
    let d := rOuter - rInner
    let delay := 2 * (d + 2 * M * Real.log ((rOuter - 2 * M) / (rInner - 2 * M)))
    ∃ qIn vIn aIn qOut vOut aOut : ℝ → Fin 4 → ℝ,
      SchwarzschildRadialNullSegment M d qIn vIn aIn ∧
      SchwarzschildRadialNullSegment M d qOut vOut aOut ∧
      qIn 0 = ![0, rOuter, π / 2, 0] ∧
      qIn d = qOut 0 ∧ qOut 0 1 = rInner ∧
      qOut d = ![delay, rOuter, π / 2, 0] ∧
      staticProperTime (-(1 - 2 * M / rOuter)) (qOut d 0 - qIn 0 0) =
        √(1 - 2 * M / rOuter) * delay := by
  intro d delay
  let T := schwarzschildRadialTimePrimitive M
  let legTime := T rOuter - T rInner
  have hDelay : 2 * legTime = delay := by
    dsimp [legTime, delay, d, T, schwarzschildRadialTimePrimitive]
    rw [Real.log_div (sub_pos.mpr (hInner.trans hRadii)).ne' (sub_pos.mpr hInner).ne']
    ring
  let rIn (s : ℝ) := rOuter + (-1 : ℝ) * s
  let rOut (s : ℝ) := rInner + 1 * s
  let fIn (s : ℝ) := 1 - 2 * M / rIn s
  let fOut (s : ℝ) := 1 - 2 * M / rOut s
  let tIn (s : ℝ) := 0 + (-1 : ℝ) * (T (rIn s) - T rOuter)
  let tOut (s : ℝ) := legTime + 1 * (T (rOut s) - T rInner)
  let qIn (s : ℝ) : Fin 4 → ℝ := ![tIn s, rIn s, π / 2, 0]
  let qOut (s : ℝ) : Fin 4 → ℝ := ![tOut s, rOut s, π / 2, 0]
  let vIn (s : ℝ) : Fin 4 → ℝ := ![(fIn s)⁻¹, -1, 0, 0]
  let vOut (s : ℝ) : Fin 4 → ℝ := ![(fOut s)⁻¹, 1, 0, 0]
  let aIn (s : ℝ) : Fin 4 → ℝ := ![-(2 * M / rIn s ^ 2) * (-1 : ℝ) / fIn s ^ 2, 0, 0, 0]
  let aOut (s : ℝ) : Fin 4 → ℝ := ![-(2 * M / rOut s ^ 2) * 1 / fOut s ^ 2, 0, 0, 0]
  have hIn : SchwarzschildRadialNullSegment M d qIn vIn aIn :=
    affine_radial_schwarzschild_model (M := M) (R := rOuter) (σ := -1)
      (tStart := 0) (d := d) hM (by norm_num) (by
        intro s hs
        have hsd : s ≤ rOuter - rInner := hs.2
        linarith)
  have hOut : SchwarzschildRadialNullSegment M d qOut vOut aOut :=
    affine_radial_schwarzschild_model (M := M) (R := rInner) (σ := 1)
      (tStart := legTime) (d := d) hM (by norm_num) (by
        intro s hs
        have hs0 : 0 ≤ s := hs.1
        linarith)
  have hRinEnd : rIn d = rInner := by dsimp [rIn, d]; ring
  have hRoutEnd : rOut d = rOuter := by dsimp [rOut, d]; ring
  have hStart : qIn 0 = ![0, rOuter, π / 2, 0] := by
    simp [qIn, tIn, rIn]
  have hReflect : qIn d = qOut 0 := by
    change ![tIn d, rIn d, π / 2, 0] = ![tOut 0, rOut 0, π / 2, 0]
    simp [tIn, tOut, rOut, hRinEnd, legTime, neg_sub]
  have hReturn : qOut d = ![delay, rOuter, π / 2, 0] := by
    change ![tOut d, rOut d, π / 2, 0] = ![delay, rOuter, π / 2, 0]
    have hTime : tOut d = delay := by
      unfold tOut
      rw [hRoutEnd]
      change legTime + 1 * legTime = delay
      linarith
    rw [hTime, hRoutEnd]
  refine ⟨qIn, vIn, aIn, qOut, vOut, aOut, hIn, hOut, hStart, hReflect, ?_, hReturn, ?_⟩
  · change rOut 0 = rInner
    simp [rOut]
  · rw [hReturn, hStart]
    simp [staticProperTime]

end Coelestis.GeneralRelativity
