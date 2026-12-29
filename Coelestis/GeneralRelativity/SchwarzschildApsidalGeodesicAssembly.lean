import Coelestis.GeneralRelativity.SchwarzschildBinet
import Stoodfast.Fields.Astrophysics.Relativity

/-!
# GR-03 · A bound eccentric Schwarzschild geodesic through its apsides

Units are (G=c=1). In the equatorial Schwarzschild exterior, take a positive mass,
semi-latus rectum and angular momentum, with eccentricity strictly between zero and one.
The bound (2M(3+e)<p) separates the two apsides from the third radial root. The angular
momentum is tied to the apsides by the displayed Binet coefficient relation.

The Binet orbit's positive reciprocal radius gives a global proper-time clock. Its inverse
reparametrizes the orbit, and the conserved Killing energy determines the coordinate time.
The resulting curve satisfies the full lowered geodesic equation with unit timelike speed,
including at each radial turning point. The first return to apoapsis has the angular advance
given by the exact pinned integral. The angle is lifted to the real line.
For fixed eccentricity, the pinned `precession_weak_field` limit gives the leading
advance `6πM/p` as `2M/p → 0⁺`. The equality below retains the finite-parameter integral.

Catalogue id: GR-03, using GR-49, GR-61 and GR-62. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Real Set Filter Topology intervalIntegral

namespace Coelestis.GeneralRelativity

private theorem lowered_schwarzschild_equatorial
    (M : ℝ) (x w b : Fin 4 → ℝ) (hr : x 1 ≠ 0)
    (hf : 1 - 2 * M / x 1 ≠ 0) (hθ : x 2 = π / 2) (hw : w 2 = 0) (hb : b 2 = 0)
    (hTime : -(1 - 2 * M / x 1) * b 0 - (2 * M / x 1 ^ 2) * w 0 * w 1 = 0)
    (hRadial : (1 - 2 * M / x 1)⁻¹ * b 1 +
      (M / x 1 ^ 2) * w 0 ^ 2 -
        (M / x 1 ^ 2) / (1 - 2 * M / x 1) ^ 2 * w 1 ^ 2 - x 1 * w 3 ^ 2 = 0)
    (hAngle : x 1 ^ 2 * b 3 + 2 * x 1 * w 1 * w 3 = 0) :
    IsLoweredGeodesicAt (Lightlike.schMetric M) x w b := by
  have hPartial (i j k : Fin 4) :
      fderiv ℝ (fun y => Lightlike.schMetric M y j k) x (Pi.single i 1) =
        if j = k then Lightlike.schDD M i j x else 0 := by
    by_cases hjk : j = k
    · subst k
      simpa [Lightlike.schMetric, Matrix.diagonal_apply, Lightlike.pd] using
        Lightlike.pd_schD M hr hf i j
    · simp [Lightlike.schMetric, Matrix.diagonal_apply, hjk]
  intro i
  simp only [metricChristoffelLower, hPartial]
  fin_cases i <;>
    simp [Fin.sum_univ_four, Lightlike.schMetric, Matrix.diagonal_apply, Lightlike.schD,
      Lightlike.schDD, hθ, hw, hb] at * <;>
    first
    | exact hTime
    | exact hRadial
    | exact hAngle
    | ring_nf at hTime hRadial hAngle ⊢ <;> assumption

private theorem apsidal_clock_has_inverse
    (f : ℝ → ℝ) (hf : Continuous f) (c : ℝ) (hc : 0 < c) (hbound : ∀ x, c ≤ f x) :
    let clock : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
    ∃ angle : ℝ → ℝ, StrictMono angle ∧
      (∀ s, clock (angle s) = s) ∧ (∀ x, angle (clock x) = x) ∧
      (∀ s, HasDerivAt angle (f (angle s))⁻¹ s) := by
  intro clock
  have hDeriv (x : ℝ) : HasDerivAt clock (f x) x :=
    (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hPos (x : ℝ) : 0 < f x := hc.trans_le (hbound x)
  have hMono := strictMono_of_hasDerivAt_pos hDeriv hPos
  have hCont : Continuous clock := continuous_iff_continuousAt.mpr fun x => (hDeriv x).continuousAt
  have hUpper : ∀ x : ℝ, 0 ≤ x → c * x ≤ clock x := by
    intro x hx
    have h := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 x) (fun t _ => hbound t)
    simpa [clock, mul_comm] using h
  have hLower : ∀ x : ℝ, x ≤ 0 → clock x ≤ c * x := by
    intro x hx
    have h := intervalIntegral.integral_mono_on hx
      (intervalIntegrable_const (μ := MeasureTheory.volume))
      (hf.intervalIntegrable (μ := MeasureTheory.volume) x 0) (fun t _ => hbound t)
    simp only [clock]
    rw [intervalIntegral.integral_symm]
    simp at h
    nlinarith
  have hTop : Tendsto clock atTop atTop :=
    tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono hUpper) (tendsto_id.const_mul_atTop hc)
  have hBot : Tendsto clock atBot atBot :=
    tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono hLower) (tendsto_id.const_mul_atBot hc)
  let iso := StrictMono.orderIsoOfSurjective clock hMono (hCont.surjective hTop hBot)
  have hRight (s : ℝ) : clock (iso.symm s) = s := iso.apply_symm_apply s
  have hLeft (x : ℝ) : iso.symm (clock x) = x := iso.symm_apply_apply x
  have hContInv : Continuous (iso.symm : ℝ → ℝ) := iso.symm.continuous
  refine ⟨iso.symm, iso.symm.strictMono, hRight, hLeft, fun s => ?_⟩
  exact HasDerivAt.of_local_left_inverse hContInv.continuousAt (hDeriv (iso.symm s))
    (hPos _).ne' (Eventually.of_forall hRight)

/-- A future-directed, proper-time timelike exterior geodesic with successive apsides and the
exact excess of its first apsidal angle over (2π). -/
theorem schwarzschild_eccentric_timelike_geodesic_apsidal_advance
    (M p e L : ℝ) (hM : 0 < M) (hp : 0 < p) (he : 0 < e) (heOne : e < 1) (hL : 0 < L)
    (hStable : 2 * M * (3 + e) < p)
    (hCoefficient : M / L ^ 2 = (p - (3 + e ^ 2) * M) / p ^ 2) :
    ∃ (q v a : ℝ → Fin 4 → ℝ) (τperi τapo : ℝ),
      0 < τperi ∧ τperi < τapo ∧
      (∀ τ, q τ ∈ Lightlike.schU M) ∧
      (∀ τ, HasDerivAt q (v τ) τ) ∧
      (∀ τ j, HasDerivAt (fun s => v s j) (a τ j) τ) ∧
      (∀ τ, IsLoweredGeodesicAt (Lightlike.schMetric M) (q τ) (v τ) (a τ)) ∧
      (∀ τ, ∑ i, ∑ j, Lightlike.schMetric M (q τ) i j * v τ i * v τ j = -1) ∧
      (∀ τ, 0 < v τ 0 ∧ q τ 2 = π / 2 ∧ schwarzschildAngularMomentum (q τ) (v τ) = L) ∧
      q 0 3 = 0 ∧ q 0 1 = p / (1 - e) ∧ q τperi 1 = p / (1 + e) ∧
      q τapo 1 = q 0 1 ∧ (∀ τ ∈ Ioo 0 τapo, q τ 1 < q 0 1) ∧
      v 0 1 = 0 ∧ v τperi 1 = 0 ∧ v τapo 1 = 0 ∧
      q τapo 3 - 2 * π = Stoodfast.Fields.Astrophysics.precessionS e (2 * M / p) := by
  obtain ⟨u, du, hu, hdu, hApoU, hApoDU⟩ :=
    schwarzschild_apsidal_orbit_exists M p e L hM hp he hStable hCoefficient
  obtain ⟨hPeriodic, hInterior, hPeriU, hBounds, hAdvance⟩ :=
    schwarzschild_apsidal_angle_integral M p e L hM hp he hStable hCoefficient
      u du hu hdu hApoU hApoDU
  let period : ℝ := ∫ χ in (0 : ℝ)..2 * π, 1 / √(1 - 2 * M / p * (3 - e * cos χ))
  change ∀ φ, u (φ + period) = u φ at hPeriodic
  change ∀ φ ∈ Ioo 0 period, (1 - e) / p < u φ at hInterior
  change u (period / 2) = (1 + e) / p at hPeriU
  change period - 2 * π = Stoodfast.Fields.Astrophysics.precessionS e (2 * M / p) at hAdvance
  have hApoReturnU : u period = (1 - e) / p := by simpa [hApoU] using hPeriodic 0
  have hPeriodPos : 0 < period := by
    let profile : ℝ → ℝ := fun χ => 1 - 2 * M / p * (3 - e * cos χ)
    have hScale : 0 < 2 * M / p := by positivity
    have hStability : 2 * M / p * (3 + e) < 1 := by
      rw [div_mul_eq_mul_div, div_lt_one hp]
      exact hStable
    have hProfile (χ : ℝ) : 0 < profile χ := by
      have hcos : 3 - e * cos χ ≤ 3 + e := by nlinarith [Real.neg_one_le_cos χ]
      have hle := mul_le_mul_of_nonneg_left hcos hScale.le
      change 0 < 1 - 2 * M / p * (3 - e * cos χ)
      linarith
    have hContProfile : Continuous profile := by dsimp [profile]; fun_prop
    have hCont : Continuous (fun χ => 1 / √(profile χ)) :=
      continuous_const.div (Real.continuous_sqrt.comp hContProfile)
        (fun χ => (Real.sqrt_pos.mpr (hProfile χ)).ne')
    exact intervalIntegral.integral_pos (by positivity) hCont.continuousOn
      (fun χ _ => (one_div_pos.mpr (Real.sqrt_pos.mpr (hProfile χ))).le)
      ⟨0, ⟨le_rfl, by positivity⟩, one_div_pos.mpr (Real.sqrt_pos.mpr (hProfile 0))⟩
  let topU := (1 + e) / p
  have hTopU : 0 < topU := by dsimp [topU]; positivity
  have hU (φ : ℝ) : 0 < u φ :=
    (div_pos (sub_pos.mpr heOne) hp).trans_le (hBounds φ).1
  have hTop (φ : ℝ) : u φ ≤ topU := (hBounds φ).2
  have hExteriorU (φ : ℝ) : 2 * M * u φ < 1 := by
    have hlt : 2 * M * topU < 1 := by
      dsimp [topU]
      rw [← mul_div_assoc, div_lt_one hp]
      nlinarith
    exact (mul_le_mul_of_nonneg_left (hTop φ) (by positivity)).trans_lt hlt
  let clockRate (φ : ℝ) : ℝ := 1 / (L * u φ ^ 2)
  let clock (φ : ℝ) : ℝ := ∫ x in (0 : ℝ)..φ, clockRate x
  have hUCont : Continuous u := continuous_iff_continuousAt.mpr fun φ => (hu φ).continuousAt
  have hClockRate : Continuous clockRate :=
    continuous_const.div (continuous_const.mul (hUCont.pow 2))
      (fun φ => mul_ne_zero hL.ne' (pow_ne_zero 2 (hU φ).ne'))
  have hClockBound (φ : ℝ) : 1 / (L * topU ^ 2) ≤ clockRate φ := by
    apply one_div_le_one_div_of_le (mul_pos hL (pow_pos (hU φ) 2))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hU φ).le (hTop φ) 2) hL.le
  obtain ⟨angle, hAngleMono, _, hAngleClock, hAngleDeriv⟩ :=
    apsidal_clock_has_inverse clockRate hClockRate (1 / (L * topU ^ 2))
      (by positivity) hClockBound
  change ∀ φ, angle (clock φ) = φ at hAngleClock
  have hAngleZero : angle 0 = 0 := by simpa [clock] using hAngleClock 0
  let τperi := clock (period / 2)
  let τapo := clock period
  have hAnglePeri : angle τperi = period / 2 := hAngleClock _
  have hAngleApo : angle τapo = period := hAngleClock _
  have hPeriPos : 0 < τperi := by
    apply hAngleMono.lt_iff_lt.mp
    rw [hAngleZero, hAnglePeri]
    positivity
  have hApoAfter : τperi < τapo := by
    apply hAngleMono.lt_iff_lt.mp
    rw [hAnglePeri, hAngleApo]
    linarith
  let radius (τ : ℝ) : ℝ := (u (angle τ))⁻¹
  let radialSpeed (τ : ℝ) : ℝ := -L * du (angle τ)
  let lapse (τ : ℝ) : ℝ := 1 - 2 * M / radius τ
  let angularSpeed (τ : ℝ) : ℝ := L / radius τ ^ 2
  have hRadiusPos (τ : ℝ) : 0 < radius τ := inv_pos.mpr (hU _)
  have hExterior (τ : ℝ) : 2 * M < radius τ := by
    change 2 * M < (u (angle τ))⁻¹
    rw [← one_div, lt_div_iff₀ (hU _)]
    exact hExteriorU _
  have hLapse (τ : ℝ) : 0 < lapse τ := by
    dsimp [lapse]
    exact sub_pos.mpr ((div_lt_one (hRadiusPos τ)).mpr (hExterior τ))
  have hAngleD (τ : ℝ) : HasDerivAt angle (angularSpeed τ) τ := by
    refine (hAngleDeriv τ).congr_deriv ?_
    simp only [clockRate, angularSpeed, radius, one_div, inv_inv, inv_pow, div_inv_eq_mul]
  have hRadiusD (τ : ℝ) : HasDerivAt radius (radialSpeed τ) τ := by
    refine (((hu (angle τ)).comp τ (hAngleD τ)).inv (hU _).ne').congr_deriv ?_
    dsimp [radius, radialSpeed, angularSpeed]
    rw [inv_pow, div_inv_eq_mul]
    field_simp [(hU (angle τ)).ne'] <;> ring
  let W (x : ℝ) : ℝ := (1 - 2 * M * x) * (1 + L ^ 2 * x ^ 2)
  let E := √(W ((1 - e) / p))
  have hWPos : 0 < W ((1 - e) / p) := by
    rw [← hApoU]
    exact mul_pos (sub_pos.mpr (hExteriorU 0)) (by positivity)
  have hEnergyPos : 0 < E := Real.sqrt_pos.mpr hWPos
  have hEnergySq : E ^ 2 = W ((1 - e) / p) := Real.sq_sqrt hWPos.le
  have hFirstIntegral (φ : ℝ) : L ^ 2 * du φ ^ 2 + W (u φ) = E ^ 2 := by
    let total (x : ℝ) := L ^ 2 * du x ^ 2 + W (u x)
    have hTotal (x : ℝ) : HasDerivAt total 0 x := by
      have hPot :=
        (((hu x).const_mul (2 * M)).const_sub 1).mul
          ((((hu x).pow 2).const_mul (L ^ 2)).const_add 1)
      refine ((((hdu x).pow 2).const_mul (L ^ 2)).add hPot).congr_deriv ?_
      simp only [Pi.pow_apply]
      field_simp [hL.ne'] <;> ring
    have hConst := is_const_of_deriv_eq_zero (fun x => (hTotal x).differentiableAt)
      (fun x => (hTotal x).deriv)
    simpa [total, hApoU, hApoDU, hEnergySq] using hConst φ 0
  have hRadialEnergy (τ : ℝ) :
      E ^ 2 - radialSpeed τ ^ 2 = lapse τ * (1 + L ^ 2 / radius τ ^ 2) := by
    have h := hFirstIntegral (angle τ)
    simp only [W] at h
    dsimp [radialSpeed, lapse, radius]
    simp only [div_eq_mul_inv, inv_pow, inv_inv]
    linear_combination -h
  let timeSpeed (τ : ℝ) : ℝ := E / lapse τ
  let time (τ : ℝ) : ℝ := ∫ s in (0 : ℝ)..τ, timeSpeed s
  have hLapseD (τ : ℝ) :
      HasDerivAt lapse ((2 * M / radius τ ^ 2) * radialSpeed τ) τ := by
    have hQuotient := (hasDerivAt_const τ (2 * M)).div (hRadiusD τ) (hRadiusPos τ).ne'
    refine (hQuotient.const_sub 1).congr_deriv ?_
    ring
  have hTimeCont : Continuous timeSpeed := continuous_const.div
    (continuous_iff_continuousAt.mpr fun τ => (hLapseD τ).continuousAt)
    (fun τ => (hLapse τ).ne')
  let timeAccel (τ : ℝ) : ℝ := -(2 * M / radius τ ^ 2) * timeSpeed τ * radialSpeed τ / lapse τ
  let radialAccel (τ : ℝ) : ℝ :=
    -M / radius τ ^ 2 + L ^ 2 / radius τ ^ 3 - 3 * M * L ^ 2 / radius τ ^ 4
  let angleAccel (τ : ℝ) : ℝ := -(2 * radialSpeed τ * angularSpeed τ) / radius τ
  have hTimeAccel (τ : ℝ) : HasDerivAt timeSpeed (timeAccel τ) τ := by
    refine ((hasDerivAt_const τ E).div (hLapseD τ) (hLapse τ).ne').congr_deriv ?_
    dsimp [timeAccel, timeSpeed]
    field_simp [(hLapse τ).ne'] <;> ring
  have hRadialAccel (τ : ℝ) : HasDerivAt radialSpeed (radialAccel τ) τ := by
    refine (((hdu (angle τ)).comp τ (hAngleD τ)).const_mul (-L)).congr_deriv ?_
    dsimp [radialAccel, angularSpeed, radius]
    simp only [div_eq_mul_inv, inv_pow, inv_inv]
    field_simp [hL.ne'] <;> ring
  have hAngleAccel (τ : ℝ) : HasDerivAt angularSpeed (angleAccel τ) τ := by
    refine ((hasDerivAt_const τ L).div ((hRadiusD τ).pow 2)
      (pow_ne_zero 2 (hRadiusPos τ).ne')).congr_deriv ?_
    dsimp [angleAccel, angularSpeed]
    field_simp [(hRadiusPos τ).ne'] <;> ring
  let q (τ : ℝ) : Fin 4 → ℝ := ![time τ, radius τ, π / 2, angle τ]
  let v (τ : ℝ) : Fin 4 → ℝ := ![timeSpeed τ, radialSpeed τ, 0, angularSpeed τ]
  let a (τ : ℝ) : Fin 4 → ℝ := ![timeAccel τ, radialAccel τ, 0, angleAccel τ]
  have hVelocity (τ : ℝ) : HasDerivAt q (v τ) τ := by
    apply hasDerivAt_pi.mpr
    intro j
    fin_cases j
    · exact (hTimeCont.integral_hasStrictDerivAt 0 τ).hasDerivAt
    · exact hRadiusD τ
    · exact hasDerivAt_const τ _
    · exact hAngleD τ
  have hAcceleration (τ : ℝ) (j : Fin 4) : HasDerivAt (fun s => v s j) (a τ j) τ := by
    fin_cases j
    · exact hTimeAccel τ
    · exact hRadialAccel τ
    · exact hasDerivAt_const τ 0
    · exact hAngleAccel τ
  have hGeodesic (τ : ℝ) : IsLoweredGeodesicAt (Lightlike.schMetric M) (q τ) (v τ) (a τ) := by
    refine lowered_schwarzschild_equatorial M _ _ _ (hRadiusPos τ).ne' (hLapse τ).ne'
      rfl rfl rfl ?_ ?_ ?_
    · change -(lapse τ) * timeAccel τ - (2 * M / radius τ ^ 2) *
        timeSpeed τ * radialSpeed τ = 0
      dsimp [timeAccel]
      field_simp [(hLapse τ).ne', (hRadiusPos τ).ne'] <;> ring
    · change (lapse τ)⁻¹ * radialAccel τ + (M / radius τ ^ 2) * timeSpeed τ ^ 2 -
        (M / radius τ ^ 2) / lapse τ ^ 2 * radialSpeed τ ^ 2 -
        radius τ * angularSpeed τ ^ 2 = 0
      dsimp [timeSpeed, angularSpeed]
      calc
        _ = (lapse τ)⁻¹ * radialAccel τ + (M / radius τ ^ 2) / lapse τ ^ 2 *
            (E ^ 2 - radialSpeed τ ^ 2) - L ^ 2 / radius τ ^ 3 := by
              field_simp [(hLapse τ).ne', (hRadiusPos τ).ne'] <;> ring
        _ = 0 := by
          rw [hRadialEnergy τ]
          dsimp [radialAccel]
          field_simp [(hLapse τ).ne', (hRadiusPos τ).ne']
          <;> simp only [lapse]
          <;> field_simp [(hRadiusPos τ).ne'] <;> ring
    · change radius τ ^ 2 * angleAccel τ + 2 * radius τ * radialSpeed τ * angularSpeed τ = 0
      dsimp [angleAccel]
      field_simp [(hRadiusPos τ).ne'] <;> ring
  have hUnit (τ : ℝ) : ∑ i, ∑ j, Lightlike.schMetric M (q τ) i j * v τ i * v τ j = -1 := by
    calc
      _ = -(lapse τ) * timeSpeed τ ^ 2 +
          (lapse τ)⁻¹ * radialSpeed τ ^ 2 + radius τ ^ 2 * angularSpeed τ ^ 2 := by
        simp [Lightlike.schMetric, Lightlike.schD, Matrix.diagonal_apply, Fin.sum_univ_four,
          q, v, lapse] <;> ring
      _ = -(E ^ 2 - radialSpeed τ ^ 2) / lapse τ + L ^ 2 / radius τ ^ 2 := by
        dsimp [timeSpeed, angularSpeed]
        field_simp [(hLapse τ).ne', (hRadiusPos τ).ne'] <;> ring
      _ = -1 := by
        rw [hRadialEnergy τ]
        field_simp [(hLapse τ).ne', (hRadiusPos τ).ne'] <;> ring
  have hRadiusApo : radius 0 = p / (1 - e) := by
    simp [radius, hAngleZero, hApoU, inv_div]
  have hRadiusPeri : radius τperi = p / (1 + e) := by
    simp [radius, hAnglePeri, hPeriU, inv_div]
  have hRadiusReturn : radius τapo = radius 0 := by
    simp [radius, hAngleApo, hApoReturnU, hAngleZero, hApoU]
  have hApoMax (τ : ℝ) : radius τ ≤ radius 0 := by
    rw [hRadiusApo, ← inv_div]
    exact (inv_le_inv₀ (hU _) (div_pos (sub_pos.mpr heOne) hp)).2 (hBounds _).1
  have hPeriMin (τ : ℝ) : radius τperi ≤ radius τ := by
    rw [hRadiusPeri, ← inv_div]
    exact (inv_le_inv₀ hTopU (hU _)).2 (hTop _)
  have hTurnApo : radialSpeed 0 = 0 := by
    have h : IsLocalMax radius 0 := Eventually.of_forall hApoMax
    exact (hRadiusD 0).deriv.symm.trans h.deriv_eq_zero
  have hTurnPeri : radialSpeed τperi = 0 := by
    have h : IsLocalMin radius τperi := Eventually.of_forall hPeriMin
    exact (hRadiusD τperi).deriv.symm.trans h.deriv_eq_zero
  have hTurnReturn : radialSpeed τapo = 0 := by
    have h : IsLocalMax radius τapo := Eventually.of_forall fun τ => by
      rw [hRadiusReturn]
      exact hApoMax τ
    exact (hRadiusD τapo).deriv.symm.trans h.deriv_eq_zero
  have hInExterior (τ : ℝ) : q τ ∈ Lightlike.schU M := by
    change 2 * M < radius τ ∧ 0 < π / 2 ∧ π / 2 < π
    exact ⟨hExterior τ, by positivity, by linarith [pi_pos]⟩
  refine ⟨q, v, a, τperi, τapo, hPeriPos, hApoAfter, hInExterior,
    hVelocity, hAcceleration, hGeodesic, hUnit, ?_,
    hAngleZero, hRadiusApo, hRadiusPeri, hRadiusReturn, ?_,
    hTurnApo, hTurnPeri, hTurnReturn, ?_⟩
  · intro τ
    refine ⟨div_pos hEnergyPos (hLapse τ), rfl, ?_⟩
    change radius τ ^ 2 * Real.sin (π / 2) ^ 2 * angularSpeed τ = L
    rw [Real.sin_pi_div_two]
    dsimp [angularSpeed]
    field_simp [(hRadiusPos τ).ne']
  · intro τ hτ
    have hIn : angle τ ∈ Ioo 0 period := by
      rw [← hAngleZero, ← hAngleApo]
      exact ⟨hAngleMono hτ.1, hAngleMono hτ.2⟩
    change radius τ < radius 0
    rw [hRadiusApo, ← inv_div]
    exact (inv_lt_inv₀ (hU _) (div_pos (sub_pos.mpr heOne) hp)).2 (hInterior _ hIn)
  · change angle τapo - 2 * π = _
    rw [hAngleApo]
    exact hAdvance

end Coelestis.GeneralRelativity
