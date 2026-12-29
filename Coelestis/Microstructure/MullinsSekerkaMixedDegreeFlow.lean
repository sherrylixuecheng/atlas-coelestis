import Coelestis.Microstructure.MullinsSekerkaHarmonicFlowSector

/-!
# MK-12 · Finite mixtures of harmonic shape degrees

For the one-sided quasistatic exterior model of Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607, add finitely
many polynomial heights and their separately calibrated radial
fields. The sum perturbs a single radius in each chart and has one
outward normal. The vanishing base amplitude of each disturbance
makes its radial first variation independent of the other degrees'
displacements. The tangential gradient contributes zero at first
order. Thus the joint physical derivative is the sum of the sector
responses, with each degree retaining its own exponent.

The field uses the same sectoral calibration as the fixed-degree
construction. For harmonic homogeneous inputs this gives the finite
spectral sum. This is a frozen-radius first variation; it does not
assert exact nonlinear Gibbs–Thomson matching or convergence of
infinite mixtures. The polynomial and frame notation comes from
Apache-2.0 `gleason-theorem-lean` at commit
`6d574e041bcde06c43b7010caa56bbb87f8cb342`.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set SphericalHarmonics
open scoped Matrix Topology BigOperators

namespace Coelestis.Microstructure

/-- A polynomial height in the radial sphere chart centred at the frame's north pole. -/
noncomputable def mullinsSekerkaMixedFrameHeight (Q : Rotation) (P : Poly3) (x y : ℝ) : ℝ :=
  MvPolynomial.eval (Q (WithLp.toLp 2
    (![x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)] : Fin 3 → ℝ))).ofLp P

/-- One joint interface and exterior field, with a separately calibrated
radial kernel for each entry of the finite mixture. -/
noncomputable def mullinsSekerkaMixedFrameVelocity {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R M : ℝ) (Q : Rotation) (P : ι → Poly3) : ℝ → ℝ :=
  let H := fun i => mullinsSekerkaMixedFrameHeight Q (P i)
  let base := mullinsSekerkaRadialField Δ Γ R
  mullinsSekerkaMovingExteriorVelocity R M
    (fun x y => ∑ i ∈ modes, H i x y)
    (fun e r x y => base r + ∑ i ∈ modes,
      (mullinsSekerkaSectoralExteriorField (m i) Δ Γ R e r 0 0 - base r) * H i x y)

private noncomputable def mixedAmplitude (m : ℕ) (Δ Γ R e : ℝ) : ℝ :=
  Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * mullinsSekerkaSectoral m x y) -
    mullinsSekerkaRadialField Δ Γ R (R + e)

private theorem sectoralKernel_eq_amplitude (m : ℕ) (Δ Γ R e r : ℝ) :
    mullinsSekerkaSectoralExteriorField m Δ Γ R e r 0 0 =
      mullinsSekerkaRadialField Δ Γ R r + mixedAmplitude m Δ Γ R e * ((R + e) / r) ^ (m + 2) := by
  unfold mullinsSekerkaSectoralExteriorField mixedAmplitude
  simp [(mullinsSekerka_sectoral_periodic_normalized m).2]

private theorem mixedConstantChartCurvature (R : ℝ) (hR : 0 < R) :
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
  have hMixed : (fun i => ((![0, 0, -(R * ((1 : ℝ) ^ 2 + 1 ^ 2))] : Fin 3 → ℝ) i -
      (![0, 0, -(R * (1 ^ 2 + 0 ^ 2))]) i - (![0, 0, -(R * (0 ^ 2 + 1 ^ 2))]) i) / 2) =
      ![0, 0, 0] := by
    funext i
    fin_cases i <;> norm_num
    ring
  rw [hMixed]
  have hJet : mullinsSekerkaRadialJetCurvature R 0 0 0 0 0 = 2 / R := by
    rw [mullinsSekerka_radial_jet_curvature_eq R 0 0 0 0 0 hR]
    simp [Real.sqrt_sq hR.le]
    field_simp [hR.ne']
    ring
  simpa [mullinsSekerkaRadialJetCurvature] using hJet

private theorem mixedSectoralSmooth (m : ℕ) :
    ContDiffAt ℝ 2 (Function.uncurry (mullinsSekerkaSectoral m)) (0, 0) := by
  have hPolar : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => 1 - z.1 ^ 2) (0, 0) := by fun_prop
  have hPolar0 : (fun z : ℝ × ℝ => 1 - z.1 ^ 2) (0, 0) ≠ 0 := by norm_num
  exact (hPolar.rpow_const_of_ne hPolar0).mul
    (show ContDiffAt ℝ 2 (fun z : ℝ × ℝ => Real.cos (((m : ℝ) + 1) * z.2)) (0, 0)
      by fun_prop)

private theorem mixedAmplitude_jet (m : ℕ) (Δ Γ R : ℝ) (hR : 0 < R) :
    mixedAmplitude m Δ Γ R 0 = 0 ∧ DifferentiableAt ℝ (mixedAmplitude m Δ Γ R) 0 := by
  have hBaseValue : mullinsSekerkaRadialField Δ Γ R R = 2 * Γ / R := by
    unfold mullinsSekerkaRadialField
    field_simp [hR.ne']
    ring
  constructor
  · simp only [mixedAmplitude, zero_mul, add_zero, mixedConstantChartCurvature R hR, hBaseValue]
    ring
  · have hHeight := (mullinsSekerka_radial_chart_curvature_deriv R
      (mullinsSekerkaSectoral m) hR (mixedSectoralSmooth m)).differentiableAt
    have hBase := (mullinsSekerka_radialField_hasDerivAt Δ Γ R R hR.ne').differentiableAt
    have hs : DifferentiableAt ℝ (fun e : ℝ => R + e) 0 := by fun_prop
    exact (hHeight.const_mul Γ).sub
      (hBase.hasDerivAt.comp_of_eq 0 hs.hasDerivAt (by simp)).differentiableAt

private theorem mixedHeight_differentiable (Q : Rotation) (P : Poly3) (x y : ℝ → ℝ)
    (hx : DifferentiableAt ℝ x 0) (hy : DifferentiableAt ℝ y 0)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    DifferentiableAt ℝ (fun t => mullinsSekerkaMixedFrameHeight Q P (x t) (y t)) 0 := by
  let V (t : ℝ) : E3 := WithLp.toLp 2 (![x t, y t, Real.sqrt (1 - x t ^ 2 - y t ^ 2)] : Fin 3 → ℝ)
  have hz0 : (fun t => 1 - x t ^ 2 - y t ^ 2) 0 ≠ 0 := by simp [hx0, hy0]
  have hz := ((differentiableAt_const (1 : ℝ)).sub (hx.pow 2) |>.sub (hy.pow 2)).sqrt hz0
  have hv : DifferentiableAt ℝ V 0 := by
    apply (differentiableAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have hvQ : DifferentiableAt ℝ (fun t => Q (V t)) 0 :=
    (Q.toContinuousLinearEquiv.differentiableAt).comp 0 hv
  have hvCoord (i : Fin 3) : DifferentiableAt ℝ (fun t => (Q (V t)).ofLp i) 0 :=
    (differentiableAt_piLp 2).mp hvQ i
  change DifferentiableAt ℝ (fun t => MvPolynomial.eval (Q (V t)).ofLp P) 0
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    simpa only [map_add] using (hp.hasDerivAt.fun_add hq.hasDerivAt).differentiableAt
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.eval_X] using
      (hp.hasDerivAt.fun_mul (hvCoord i).hasDerivAt).differentiableAt

set_option maxHeartbeats 1000000 in
private theorem separatedFiniteVelocity_deriv {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R M : ℝ) (H : ι → ℝ → ℝ → ℝ)
    (hR : 0 < R) (hX : ∀ i ∈ modes, DifferentiableAt ℝ (fun x => H i x 0) 0)
    (hY : ∀ i ∈ modes, DifferentiableAt ℝ (H i 0) 0) :
    let b := fun r : ℝ => ((Δ - 2 * Γ / R) * R) / r ^ 2
    let height := fun x y => ∑ i ∈ modes, H i x y
    let field := fun e r x y => mullinsSekerkaRadialField Δ Γ R r + ∑ i ∈ modes,
      mixedAmplitude (m i) Δ Γ R e * ((R + e) / r) ^ (m i + 2) * H i x y
    HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M height field)
      (M * (deriv b R * height 0 0 + ∑ i ∈ modes,
        deriv (mixedAmplitude (m i) Δ Γ R) 0 * (-((m i : ℝ) + 2) / R) * H i 0 0)) 0 := by
  let b := fun r : ℝ => ((Δ - 2 * Γ / R) * R) / r ^ 2
  let height := fun x y => ∑ i ∈ modes, H i x y
  let s := fun e : ℝ => R + e * height 0 0
  let A := fun i => mixedAmplitude (m i) Δ Γ R
  let F := fun i e r => A i e * ((R + e) / r) ^ (m i + 2)
  let field := fun e r x y => mullinsSekerkaRadialField Δ Γ R r +
    ∑ i ∈ modes, F i e r * H i x y
  let rad := fun e => derivWithin (fun r => field e r 0 0) (Ici (s e)) (s e)
  let c := fun i => H i 0 0
  let d := deriv b R * height 0 0 + ∑ i ∈ modes,
    deriv (A i) 0 * (-((m i : ℝ) + 2) / R) * c i
  have hs0 : s 0 = R := by simp [s]
  have hs : HasDerivAt s (height 0 0) 0 := by
    simpa [s] using ((hasDerivAt_id' (0 : ℝ)).mul_const (height 0 0)).const_add R
  have hsNe : s 0 ≠ 0 := by simpa only [hs0] using hR.ne'
  have hsPos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < s e :=
    continuousAt_const.eventually_lt hs.continuousAt (by simpa only [hs0] using hR)
  have hAmplitude (i : ι) : A i 0 = 0 ∧ DifferentiableAt ℝ (A i) 0 :=
    mixedAmplitude_jet (m i) Δ Γ R hR
  have hF (i : ι) : HasDerivAt (fun e => F i e (s e)) (deriv (A i) 0) 0 := by
    let factor := fun e => ((R + e) / s e) ^ (m i + 2)
    have hFactor : DifferentiableAt ℝ factor 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add R).differentiableAt.div hs.differentiableAt hsNe).pow _)
    have hd := (hAmplitude i).2.hasDerivAt.fun_mul hFactor.hasDerivAt
    simpa [factor, F, hs0, hR.ne', (hAmplitude i).1] using hd
  have hFZero (i : ι) (r : ℝ) : F i 0 r = 0 := by simp [F, (hAmplitude i).1]
  have hTerm (i : ι) (e r : ℝ) (hr : 0 < r) :
      HasDerivAt (fun t => F i e t * c i)
        (F i e r * (-((m i : ℝ) + 2) / r) * c i) r := by
    have hFactor (t : ℝ) : ((R + e) / t) ^ (m i + 2) =
        ((R + e) / r) ^ (m i + 2) * (r / t) ^ (m i + 2) := by
      rw [← mul_pow]
      congr 1
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [ht, hr.ne']
    convert (((mullinsSekerka_exterior_mode_deriv (m i) r hr).const_mul (F i e r)).mul_const (c i))
      using 1
    funext t
    unfold F
    rw [hFactor]
    ring
  have hRadEq : rad =ᶠ[𝓝 (0 : ℝ)] fun e => b (s e) +
      ∑ i ∈ modes, F i e (s e) * (-((m i : ℝ) + 2) / s e) * c i := by
    filter_upwards [hsPos] with e he
    have hd := (mullinsSekerka_radialField_hasDerivAt Δ Γ R (s e) he.ne').fun_add
      (HasDerivAt.fun_sum (u := modes) fun i _ => hTerm i e (s e) he)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (s e))
  have hBase : DifferentiableAt ℝ b R :=
    (differentiableAt_const _).div ((differentiableAt_id (x := R)).pow 2) (pow_ne_zero 2 hR.ne')
  have hBaseMove := hBase.hasDerivAt.comp_of_eq 0 hs hs0.symm
  have hPert (i : ι) :
      HasDerivAt (fun e => F i e (s e) * (-((m i : ℝ) + 2) / s e) * c i)
        (deriv (A i) 0 * (-((m i : ℝ) + 2) / R) * c i) 0 := by
    have hCoeff : DifferentiableAt ℝ (fun e => -((m i : ℝ) + 2) / s e) 0 :=
      (differentiableAt_const _).div hs.differentiableAt hsNe
    simpa [hs0, hFZero] using ((hF i).fun_mul hCoeff.hasDerivAt).mul_const (c i)
  have hRad : HasDerivAt rad d 0 :=
    (hBaseMove.fun_add (HasDerivAt.fun_sum (u := modes) fun i _ => hPert i)).congr_of_eventuallyEq hRadEq
  have hGradX (e r : ℝ) : mullinsSekerkaChartGradient field e r 0 =
      (∑ i ∈ modes, F i e r * deriv (fun x => H i x 0) 0) / r := by
    change deriv (fun x => field e r x 0) 0 / r = _
    rw [((HasDerivAt.fun_sum (u := modes) fun i hi =>
      (hX i hi).hasDerivAt.const_mul (F i e r)).const_add (mullinsSekerkaRadialField Δ Γ R r)).deriv]
  have hGradY (e r : ℝ) : mullinsSekerkaChartGradient field e r 1 =
      (∑ i ∈ modes, F i e r * deriv (H i 0) 0) / r := by
    change deriv (fun y => field e r 0 y) 0 / r = _
    rw [((HasDerivAt.fun_sum (u := modes) fun i hi =>
      (hY i hi).hasDerivAt.const_mul (F i e r)).const_add (mullinsSekerkaRadialField Δ Γ R r)).deriv]
  have hGradXc : ContinuousAt (fun e => mullinsSekerkaChartGradient field e (s e) 0) 0 := by
    simp_rw [hGradX]
    exact ((HasDerivAt.fun_sum (u := modes) fun i _ =>
      (hF i).mul_const (deriv (fun x => H i x 0) 0)).continuousAt).div hs.continuousAt hsNe
  have hGradYc : ContinuousAt (fun e => mullinsSekerkaChartGradient field e (s e) 1) 0 := by
    simp_rw [hGradY]
    exact ((HasDerivAt.fun_sum (u := modes) fun i _ =>
      (hF i).mul_const (deriv (H i 0) 0)).continuousAt).div hs.continuousAt hsNe
  have hGradX0 : mullinsSekerkaChartGradient field 0 R 0 = 0 := by simp [hGradX, hFZero]
  have hGradY0 : mullinsSekerkaChartGradient field 0 R 1 = 0 := by simp [hGradY, hFZero]
  let p := deriv (fun x => height x 0) 0
  let q := deriv (height 0) 0
  have hNormal := mullinsSekerka_chart_normal_flux_deriv R (height 0 0) p q d hR
    (fun _ => 0) (fun _ => 0) rad (differentiableAt_const _) (differentiableAt_const _) rfl rfl hRad
  have hSlice : HasDerivAt
      (mullinsSekerkaMovingExteriorVelocity R M height (fun e r _ _ => field e r 0 0)) (M * d) 0 := by
    change HasDerivAt
      (fun e => mullinsSekerkaMovingExteriorVelocity R M height (fun t r _ _ => field t r 0 0) e)
      (M * d) 0
    simpa [mullinsSekerkaMovingExteriorVelocity, mullinsSekerkaChartGradient, s, rad, p, q, height]
      using hNormal.const_mul M
  exact (mullinsSekerka_exterior_velocity_radial_slice_deriv_iff R M height field (M * d) hR
    hGradX0 hGradY0 hGradXc hGradYc).mpr hSlice

private theorem mixedSectoral_calibration (m : ℕ) (Δ Γ R M : ℝ) (hm : 0 < m) (hR : 0 < R) :
    M * (deriv (fun r : ℝ => ((Δ - 2 * Γ / R) * R) / r ^ 2) R +
      deriv (mixedAmplitude m Δ Γ R) 0 * (-((m : ℝ) + 2) / R)) =
    mullinsSekerkaModeGrowth m Δ Γ R M := by
  let Y := mullinsSekerkaSectoral m
  have hUnit : Y 0 0 = 1 := (mullinsSekerka_sectoral_periodic_normalized m).2
  have hX : DifferentiableAt ℝ (fun x => Y x 0) 0 := by
    change DifferentiableAt ℝ (Function.uncurry Y ∘ fun x : ℝ => (x, (0 : ℝ))) 0
    exact ((mixedSectoralSmooth m).comp (f := fun x : ℝ => (x, (0 : ℝ))) 0 (by fun_prop)).differentiableAt
      (by decide)
  have hY : DifferentiableAt ℝ (Y 0) 0 := by
    change DifferentiableAt ℝ (Function.uncurry Y ∘ fun y : ℝ => ((0 : ℝ), y)) 0
    exact ((mixedSectoralSmooth m).comp (f := fun y : ℝ => ((0 : ℝ), y)) 0 (by fun_prop)).differentiableAt
      (by decide)
  have hOne := separatedFiniteVelocity_deriv Finset.univ (fun _ : Unit => m) Δ Γ R M
    (fun _ => Y) hR (fun _ _ => hX) (fun _ _ => hY)
  have hField : (fun e r x y => mullinsSekerkaRadialField Δ Γ R r +
      mixedAmplitude m Δ Γ R e * ((R + e) / r) ^ (m + 2) * Y x y) =
      mullinsSekerkaSectoralExteriorField m Δ Γ R := by
    funext e r x y
    unfold mullinsSekerkaSectoralExteriorField mixedAmplitude
    change _ = mullinsSekerkaRadialField Δ Γ R r +
      (Γ * mullinsSekerkaRadialChartCurvature (fun x' y' => R + e * Y x' y') -
        mullinsSekerkaRadialField Δ Γ R (R + e * Y 0 0)) *
        ((R + e * Y 0 0) / r) ^ (m + 2) * Y x y
    rw [hUnit, mul_one]
  have hDerivative : HasDerivAt
      (mullinsSekerkaMovingExteriorVelocity R M Y (mullinsSekerkaSectoralExteriorField m Δ Γ R))
      (M * (deriv (fun r : ℝ => ((Δ - 2 * Γ / R) * R) / r ^ 2) R +
        deriv (mixedAmplitude m Δ Γ R) 0 * (-((m : ℝ) + 2) / R))) 0 := by
    rw [← hField]
    simpa [hUnit] using hOne
  exact hDerivative.unique (mullinsSekerka_sectoral_exterior_velocity_deriv m Δ Γ R M hm hR)

/-- The common moving interface has the sum of the separately calibrated
responses. When each input belongs to its harmonic homogeneous degree,
this is the physical first-order velocity on a finite spectral sum. -/
theorem mullinsSekerka_mixed_frame_velocity_deriv {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R M : ℝ) (Q : Rotation) (P : ι → Poly3)
    (hm : ∀ i ∈ modes, 0 < m i) (hR : 0 < R) :
    HasDerivAt (mullinsSekerkaMixedFrameVelocity modes m Δ Γ R M Q P)
      (∑ i ∈ modes, mullinsSekerkaMixedFrameHeight Q (P i) 0 0 *
        mullinsSekerkaModeGrowth (m i) Δ Γ R M) 0 := by
  let H := fun i => mullinsSekerkaMixedFrameHeight Q (P i)
  have h := separatedFiniteVelocity_deriv modes m Δ Γ R M H hR
    (fun i _ => mixedHeight_differentiable Q (P i) id (fun _ => 0)
      differentiableAt_id (differentiableAt_const _) rfl rfl)
    (fun i _ => mixedHeight_differentiable Q (P i) (fun _ => 0) id
      (differentiableAt_const _) differentiableAt_id rfl rfl)
  have hFun :
      mullinsSekerkaMixedFrameVelocity modes m Δ Γ R M Q P =
        mullinsSekerkaMovingExteriorVelocity R M (fun x y => ∑ i ∈ modes, H i x y)
          (fun e r x y => mullinsSekerkaRadialField Δ Γ R r + ∑ i ∈ modes,
            mixedAmplitude (m i) Δ Γ R e * ((R + e) / r) ^ (m i + 2) * H i x y) := by
    unfold mullinsSekerkaMixedFrameVelocity
    simp only [sectoralKernel_eq_amplitude, add_sub_cancel_left, H]
  rw [hFun]
  apply h.congr_deriv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mixedSectoral_calibration (m i) Δ Γ R M (hm i hi) hR]
  ring

end Coelestis.Microstructure
