import Coelestis.Microstructure.MullinsSekerkaSectoralPolarResidual

/-!
# MK-12 · Sectoral normal-velocity first variation on the reference sphere

For the one-sided quasistatic sectoral calculation of Mullins and
Sekerka (1963), `mullins1963morphological`, doi:10.1063/1.1702607,
pull back the ambient harmonic polynomial to the actual outward
orthonormal radial chart at each reference point. The sphere's
exterior field is the radial base plus the same equator-normalized
decaying disturbance already used for the Gibbs–Thomson calculation.

The angular gradient tilt contributes zero to the first variation
of the physical normal velocity. The derivative at every reference
point is the local sectoral height times the same mode exponent.
The reference radius is frozen and the result is pointwise first
order in the shape parameter.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set Matrix
open scoped Topology Matrix

namespace Coelestis.Microstructure

/-- Pull back the ambient sectoral polynomial to the rotated radial chart.
The planar coordinates remain defined at the poles. -/
noncomputable def mullinsSekerkaSectoralSphereChart (m : ℕ) (a b x y : ℝ) : ℝ :=
  let ρ := Real.sqrt (1 - a ^ 2)
  let z := Real.sqrt (1 - x ^ 2 - y ^ 2)
  let X := ρ * z + a * x
  mullinsSekerkaSectoralCartesian m
    (X * Real.cos b - y * Real.sin b) (X * Real.sin b + y * Real.cos b)

/-- The physical exterior normal velocity in the rotated chart, with the
equatorial disturbance multiplied by the actual angular profile. -/
noncomputable def mullinsSekerkaSectoralSphereNormalVelocity
    (m : ℕ) (Δ Γ R M a b : ℝ) (e : ℝ) : ℝ :=
  let H := mullinsSekerkaSectoralSphereChart m a b
  let base := mullinsSekerkaRadialField Δ Γ R
  let u := fun e r x y =>
    base r + (mullinsSekerkaSectoralExteriorField m Δ Γ R e r 0 0 - base r) * H x y
  mullinsSekerkaMovingExteriorVelocity R M H u e

private theorem velocityConstantChartCurvature (R : ℝ) (hR : 0 < R) :
    mullinsSekerkaRadialChartCurvature (fun _ _ => R) = 2 / R := by
  let D (n : ℕ) (x y : ℝ) (i : Fin 3) := iteratedDeriv n
    (fun v => mullinsSekerkaRadialChartLine (fun _ => R) x y v i) 0
  have hJets (x y : ℝ) :
      D 1 x y = ![R * x, R * y, 0] ∧ D 2 x y = ![0, 0, -(R * (x ^ 2 + y ^ 2))] := by
    simpa [D, iteratedDeriv_const] using mullinsSekerka_radial_chart_line_jets
      (fun _ => R) x y contDiffAt_const
  obtain ⟨hx, hxx⟩ := hJets 1 0
  obtain ⟨hy, hyy⟩ := hJets 0 1
  have hxy := (hJets 1 1).2
  change mullinsSekerkaSurfaceJetCurvature (D 1 1 0) (D 1 0 1) (D 2 1 0)
    (fun i => (D 2 1 1 i - D 2 1 0 i - D 2 0 1 i) / 2) (D 2 0 1) = _
  rw [hx, hy, hxx, hyy, hxy]
  have hmixed : (fun i => ((![0, 0, -(R * ((1 : ℝ) ^ 2 + 1 ^ 2))] : Fin 3 → ℝ) i -
      (![0, 0, -(R * (1 ^ 2 + 0 ^ 2))]) i - (![0, 0, -(R * (0 ^ 2 + 1 ^ 2))]) i) / 2) =
      ![0, 0, 0] := by
    funext i
    fin_cases i <;> norm_num
    ring
  rw [hmixed]
  have hJet : mullinsSekerkaRadialJetCurvature R 0 0 0 0 0 = 2 / R := by
    rw [mullinsSekerka_radial_jet_curvature_eq R 0 0 0 0 0 hR]
    simp [Real.sqrt_sq hR.le]
    field_simp [hR.ne']
    ring
  simpa [mullinsSekerkaRadialJetCurvature] using hJet

set_option maxHeartbeats 900000 in
/-- At every point of the reference sphere the exterior normal-velocity
variation is the sectoral height times the common mode exponent. -/
theorem mullinsSekerka_sectoral_sphere_normal_velocity_deriv
    (m : ℕ) (Δ Γ R M a b : ℝ) (hm : 0 < m) (hR : 0 < R) (ha : 0 ≤ 1 - a ^ 2) :
    HasDerivAt (mullinsSekerkaSectoralSphereNormalVelocity m Δ Γ R M a b)
      (mullinsSekerkaSectoral m a b * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  let Y := mullinsSekerkaSectoral m
  let H := mullinsSekerkaSectoralSphereChart m a b
  let base := mullinsSekerkaRadialField Δ Γ R
  let equator (e : ℝ) := R + e * Y 0 0
  let s (e : ℝ) := R + e * H 0 0
  let κ₀ (e : ℝ) := mullinsSekerkaRadialChartCurvature (fun x y => R + e * Y x y)
  let A (e : ℝ) := Γ * κ₀ e - base (equator e)
  let F (e r : ℝ) := A e * (equator e / r) ^ (m + 2)
  let u (e r x y : ℝ) :=
    base r + (mullinsSekerkaSectoralExteriorField m Δ Γ R e r 0 0 - base r) * H x y
  let G := mullinsSekerkaBaseGradient Δ Γ R
  let L := (m : ℝ) * ((m : ℝ) + 3) / R ^ 2
  let C := Γ * L - G
  have hUnit : Y 0 0 = 1 := (mullinsSekerka_sectoral_periodic_normalized m).2
  have hVal : H 0 0 = Y a b := by
    simpa [H, mullinsSekerkaSectoralSphereChart] using
      mullinsSekerka_sectoral_cartesian_eq_angular m a b ha
  have hU (e r x y : ℝ) : u e r x y = base r + F e r * H x y := by
    change base r +
      ((base r + (A e * (equator e / r) ^ (m + 2)) * Y 0 0) - base r) * H x y = _
    rw [hUnit, mul_one]
    ring
  have ha₀ : A 0 = 0 := by
    have hBase0 : base R = 2 * Γ / R := by
      unfold base mullinsSekerkaRadialField
      field_simp [hR.ne']
      ring
    have hCurv0 : κ₀ 0 = 2 / R := by
      simpa only [κ₀, zero_mul, add_zero] using velocityConstantChartCurvature R hR
    simp only [A, hCurv0, equator, zero_mul, add_zero, hBase0]
    ring
  have hS (d : ℝ) : HasDerivAt (fun e => R + e * d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const d).const_add R
  have hs0 : s 0 = R := by simp [s]
  have he0 : equator 0 = R := by simp [equator]
  have hsPos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < s e :=
    continuousAt_const.eventually_lt (hS (H 0 0)).continuousAt (by simpa only [hs0] using hR)
  have hePos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < equator e :=
    continuousAt_const.eventually_lt (hS (Y 0 0)).continuousAt (by simpa only [he0] using hR)
  have hBase : HasDerivAt base G R := by
    apply (mullinsSekerka_radialField_hasDerivAt Δ Γ R R hR.ne').congr_deriv
    unfold G mullinsSekerkaBaseGradient
    field_simp [hR.ne']
  have hBaseEquator : HasDerivAt (fun e => base (equator e)) G 0 := by
    change HasDerivAt (base ∘ equator) G 0
    simpa only [equator, hUnit, mul_one] using hBase.comp_of_eq 0 (hS (Y 0 0)) (by simp)
  let H₀ := mullinsSekerkaSectoralLocalProfile m 0 0
  let κEq (e : ℝ) := mullinsSekerkaRadialChartCurvature (fun x y => R + e * H₀ x y)
  obtain ⟨hEqSmooth, hEqVal, hEqLap⟩ := mullinsSekerka_sectoral_local_chart_laplace m 0 0 (by norm_num)
  have hEqCurv : HasDerivAt κEq L 0 := by
    apply (mullinsSekerka_radial_chart_curvature_deriv R H₀ hR hEqSmooth).congr_deriv
    have hLap := hEqLap.trans (mullinsSekerka_sectoral_eigenvalue m hm 0 0 (by norm_num))
    change iteratedDeriv 2 (fun x => H₀ x 0) 0 + iteratedDeriv 2 (H₀ 0) 0 =
      -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y 0 0 at hLap
    have hLap' : iteratedDeriv 2 (fun x => H₀ x 0) 0 + iteratedDeriv 2 (H₀ 0) 0 =
        -((m : ℝ) + 1) * ((m : ℝ) + 2) := by simpa only [hUnit, mul_one] using hLap
    have hH₀ : H₀ 0 0 = 1 := hEqVal.trans hUnit
    have hh : -(2 * H₀ 0 0 + iteratedDeriv 2 (fun x => H₀ x 0) 0 +
        iteratedDeriv 2 (H₀ 0) 0) = (m : ℝ) * ((m : ℝ) + 3) := by
      rw [hH₀]
      linear_combination -hLap'
    rw [hh]
  have hA : HasDerivAt A C 0 := by
    have h := mullinsSekerka_sectoral_gibbs_thomson_first_variation m Δ Γ R 0 0 hm hR (by norm_num)
    have hd := (h.fun_add (hEqCurv.const_mul Γ)).fun_sub hBaseEquator
    have hc : A =ᶠ[𝓝 (0 : ℝ)] fun e =>
        mullinsSekerkaSectoralGibbsThomsonResidual m Δ Γ R 0 0 e +
          Γ * κEq e - base (equator e) := by
      filter_upwards [hePos] with e he
      change A e = (base (equator e) + (A e * (equator e / equator e) ^ (m + 2)) *
        Y 0 0 - Γ * κEq e) + Γ * κEq e - base (equator e)
      simp [he.ne', hUnit]
    simpa only [C, zero_add] using hd.congr_of_eventuallyEq hc
  let B (e : ℝ) := (equator e / s e) ^ (m + 2)
  have hB0 : B 0 = 1 := by simp [B, hs0, he0, hR.ne']
  have hsNe : s 0 ≠ 0 := by simpa only [hs0] using hR.ne'
  have hB : DifferentiableAt ℝ B 0 :=
    ((hS (Y 0 0)).differentiableAt.div (hS (H 0 0)).differentiableAt hsNe).pow (m + 2)
  have hDiff (r : ℝ) (hr : r ≠ 0) :
      HasDerivAt (fun t => base t) ((Δ - 2 * Γ / R) * R / r ^ 2) r :=
    mullinsSekerka_radialField_hasDerivAt Δ Γ R r hr
  let g (e : ℝ) := derivWithin (fun r => u e r 0 0) (Ici (s e)) (s e)
  have hG0 : (Δ - 2 * Γ / R) * R = G * R ^ 2 := by
    unfold G mullinsSekerkaBaseGradient
    field_simp [hR.ne']
  have hNearG : g =ᶠ[𝓝 (0 : ℝ)] fun e =>
      G * R ^ 2 / (s e) ^ 2 + (A e * B e * (-((m : ℝ) + 2) / s e)) * H 0 0 := by
    filter_upwards [hsPos] with e hse
    have hPower (r : ℝ) :
        (equator e / r) ^ (m + 2) = B e * (s e / r) ^ (m + 2) := by
      unfold B
      rw [← mul_pow]
      congr 1
      by_cases hr : r = 0
      · simp [hr]
      · field_simp [hr, hse.ne']
    have hEq : (fun r => u e r 0 0) = fun r =>
        base r + ((A e * B e) * (s e / r) ^ (m + 2)) * H 0 0 := by
      funext r
      rw [hU]
      dsimp only [F]
      rw [hPower]
      ring
    have hd := (hDiff (s e) hse.ne').fun_add
      (((mullinsSekerka_exterior_mode_deriv m (s e) hse).const_mul (A e * B e)).mul_const (H 0 0))
    change derivWithin (fun r => u e r 0 0) (Ici (s e)) (s e) = _
    rw [hEq, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (s e)), hG0]
  have hg : HasDerivAt g (H 0 0 * (-2 * G / R - ((m : ℝ) + 2) / R * C)) 0 := by
    have hS' := hS (H 0 0)
    have hBaseTerm := (hasDerivAt_const (0 : ℝ) (G * R ^ 2)).fun_div (hS'.pow 2)
      (by simp [hR.ne'])
    have hCoeff := (hasDerivAt_const (0 : ℝ) (-((m : ℝ) + 2))).fun_div hS' hsNe
    have hCorrection := ((hA.fun_mul hB.hasDerivAt).fun_mul hCoeff).mul_const (H 0 0)
    refine ((hBaseTerm.fun_add hCorrection).congr_deriv ?_).congr_of_eventuallyEq hNearG
    simp only [Pi.pow_apply, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide,
      pow_one, ha₀, hB0, mul_one, zero_mul, add_zero, zero_sub]
    field_simp [hR.ne']
    <;> ring
  let p := deriv (fun x => H x 0) 0
  let q := deriv (H 0) 0
  have hSmooth : ContDiffAt ℝ 2 (Function.uncurry H) (0, 0) := by
    let ρ := Real.sqrt (1 - a ^ 2)
    let z (w : ℝ × ℝ) := Real.sqrt (1 - w.1 ^ 2 - w.2 ^ 2)
    let X (w : ℝ × ℝ) := ρ * z w + a * w.1
    have hz : ContDiffAt ℝ 2 z (0, 0) :=
      (show ContDiffAt ℝ 2 (fun w : ℝ × ℝ => 1 - w.1 ^ 2 - w.2 ^ 2) (0, 0) by
        fun_prop).sqrt (by norm_num)
    have hX : ContDiffAt ℝ 2 X (0, 0) := by unfold X; fun_prop
    change ContDiffAt ℝ 2 (Complex.reCLM ∘ fun w : ℝ × ℝ =>
      (Complex.ofRealCLM (X w * Real.cos b - w.2 * Real.sin b) +
        Complex.ofRealCLM (X w * Real.sin b + w.2 * Real.cos b) * Complex.I) ^ (m + 1)) (0, 0)
    exact Complex.reCLM.contDiff.contDiffAt.comp (0, 0) (by fun_prop)
  have hx : DifferentiableAt ℝ (fun x => H x 0) 0 := by
    have hd : ContDiffAt ℝ 2 (Function.uncurry H ∘ fun x : ℝ => (x, (0 : ℝ))) 0 :=
      hSmooth.comp (f := fun x : ℝ => (x, (0 : ℝ))) 0 (by fun_prop)
    exact hd.differentiableAt (by decide)
  have hy : DifferentiableAt ℝ (H 0) 0 := by
    have hd : ContDiffAt ℝ 2 (Function.uncurry H ∘ fun y : ℝ => ((0 : ℝ), y)) 0 :=
      hSmooth.comp (f := fun y : ℝ => ((0 : ℝ), y)) 0 (by fun_prop)
    exact hd.differentiableAt (by decide)
  have hFc : ContinuousAt (fun e => F e (s e)) 0 := hA.continuousAt.mul hB.continuousAt
  have hGradX (e : ℝ) : mullinsSekerkaChartGradient u e (s e) 0 = F e (s e) * p / s e := by
    change deriv (fun x => u e (s e) x 0) 0 / s e = _
    simp_rw [hU]
    rw [(hx.hasDerivAt.const_mul (F e (s e)) |>.const_add (base (s e))).deriv]
  have hGradY (e : ℝ) : mullinsSekerkaChartGradient u e (s e) 1 = F e (s e) * q / s e := by
    change deriv (fun y => u e (s e) 0 y) 0 / s e = _
    simp_rw [hU]
    rw [(hy.hasDerivAt.const_mul (F e (s e)) |>.const_add (base (s e))).deriv]
  have hContX : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (s e) 0) 0 := by
    simpa only [hGradX] using (hFc.mul_const p).div₀ (hS (H 0 0)).continuousAt hsNe
  have hContY : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (s e) 1) 0 := by
    simpa only [hGradY] using (hFc.mul_const q).div₀ (hS (H 0 0)).continuousAt hsNe
  have hZeroX : mullinsSekerkaChartGradient u 0 R 0 = 0 := by
    rw [← hs0, hGradX]
    simp [F, ha₀]
  have hZeroY : mullinsSekerkaChartGradient u 0 R 1 = 0 := by
    rw [← hs0, hGradY]
    simp [F, ha₀]
  have hVel := mullinsSekerka_chart_normal_flux_deriv R (H 0 0) p q _ hR
    (fun _ => 0) (fun _ => 0) g (differentiableAt_const _) (differentiableAt_const _) rfl rfl hg
  have hSlice : HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M H (fun e r _ _ => u e r 0 0))
      (H 0 0 * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
    have hd := (hVel.const_mul M).congr_deriv
      (show M * (H 0 0 * (-2 * G / R - ((m : ℝ) + 2) / R * C)) =
        H 0 0 * mullinsSekerkaModeGrowth m Δ Γ R M by
          unfold G C L mullinsSekerkaModeGrowth
          ring)
    change HasDerivAt
      (fun e => mullinsSekerkaMovingExteriorVelocity R M H (fun t r _ _ => u t r 0 0) e) _ 0
    simpa [mullinsSekerkaMovingExteriorVelocity, mullinsSekerkaChartGradient, s, g, p, q] using hd
  change HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M H u)
    (Y a b * mullinsSekerkaModeGrowth m Δ Γ R M) 0
  rw [← hVal]
  exact (mullinsSekerka_exterior_velocity_radial_slice_deriv_iff R M H u _ hR hZeroX hZeroY
    hContX hContY).mpr hSlice

end Coelestis.Microstructure
