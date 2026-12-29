import Coelestis.Microstructure.MullinsSekerkaPolynomialFrameCovariance

/-!
# MK-12 · Physical first variation of finite same-degree sums

In the one-sided quasistatic model of Mullins and Sekerka (1963),
`mullins1963morphological`, doi:10.1063/1.1702607, every component of a
fixed harmonic degree uses the same exterior radial kernel. A chart
height `c` moves along the same sequence of radii as the equatorial
reference at shape parameter `c e`. The reference radial base then
cancels exactly in the difference of the two exterior gradients.
The two disturbances have the same first variation because their
amplitude vanishes at the sphere. Continuous transverse gradients
make the change of normal irrelevant to the first-order flux.

This proves additivity on actual finite polynomial-frame fields
with the common radial disturbance, including finite sums of the
rotated harmonic degree sector. Infinite harmonic sums and the
domain of their physical flux operator are separate.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set SphericalHarmonics
open scoped Matrix Topology BigOperators

namespace Coelestis.Microstructure

/-- Physical frame velocity for a polynomial shape and the calibrated
exterior radial disturbance of one fixed degree. -/
noncomputable def mullinsSekerkaSectoralKernelFrameVelocity
    (m : ℕ) (Δ Γ R M : ℝ) (Q : Rotation) (P : Poly3) : ℝ → ℝ :=
  let base := mullinsSekerkaRadialField Δ Γ R
  mullinsSekerkaPolynomialFrameVelocity Q R M P base
    (fun e r => mullinsSekerkaSectoralExteriorField m Δ Γ R e r 0 0 - base r)

private theorem additivityConstantChartCurvature (R : ℝ) (hR : 0 < R) :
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

private theorem polynomialChartDifferentiable
    (Q : Rotation) (P : Poly3) (x y : ℝ → ℝ)
    (hx : DifferentiableAt ℝ x 0) (hy : DifferentiableAt ℝ y 0)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0) :
    DifferentiableAt ℝ (fun t => MvPolynomial.eval
      (Q (WithLp.toLp 2 (![x t, y t, Real.sqrt (1 - x t ^ 2 - y t ^ 2)] : Fin 3 → ℝ))).ofLp P) 0 := by
  let V (t : ℝ) : E3 := WithLp.toLp 2 (![x t, y t, Real.sqrt (1 - x t ^ 2 - y t ^ 2)] : Fin 3 → ℝ)
  have hz0 : (fun t => 1 - x t ^ 2 - y t ^ 2) 0 ≠ 0 := by simp [hx0, hy0]
  have hz : DifferentiableAt ℝ (fun t => Real.sqrt (1 - x t ^ 2 - y t ^ 2)) 0 :=
    ((differentiableAt_const (1 : ℝ)).sub (hx.pow 2) |>.sub (hy.pow 2)).sqrt hz0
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

private theorem derivativeOfEvenAtZero (f : ℝ → ℝ) (hf : Function.Even f) : deriv f 0 = 0 := by
  have hEq : (fun x => f (-x)) = f := funext hf
  have hd := deriv_comp_neg (f := f) (x := (0 : ℝ))
  rw [hEq, neg_zero] at hd
  linarith

set_option maxHeartbeats 1200000 in
/-- The actual physical chart derivative is the height of the polynomial
at the frame centre times the calibrated mode exponent. -/
theorem mullinsSekerka_sectoral_kernel_frame_deriv
    (m : ℕ) (Δ Γ R M : ℝ) (Q : Rotation) (P : Poly3) (hm : 0 < m) (hR : 0 < R) :
    HasDerivAt (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q P)
      (MvPolynomial.eval (Q (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ))).ofLp P *
        mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  let Y := mullinsSekerkaSectoral m
  let H (x y : ℝ) := MvPolynomial.eval
    (Q (WithLp.toLp 2 (![x, y, Real.sqrt (1 - x ^ 2 - y ^ 2)] : Fin 3 → ℝ))).ofLp P
  let c := H 0 0
  let s (e : ℝ) := R + e * c
  let S (e : ℝ) := R + e * Y 0 0
  let κ (e : ℝ) := mullinsSekerkaRadialChartCurvature (fun x y => R + e * Y x y)
  let base := mullinsSekerkaRadialField Δ Γ R
  let A (e : ℝ) := Γ * κ e - base (S e)
  let F (e r : ℝ) := A e * (S e / r) ^ (m + 2)
  let U := mullinsSekerkaSectoralExteriorField m Δ Γ R
  let u (e r x y : ℝ) := base r + (U e r 0 0 - base r) * H x y
  let g (e : ℝ) := derivWithin (fun r => u e r 0 0) (Ici (s e)) (s e)
  let gRef (e : ℝ) := derivWithin (fun r => U e r 0 0) (Ici (S e)) (S e)
  let σ := mullinsSekerkaModeGrowth m Δ Γ R 1
  have hUnit : Y 0 0 = 1 := (mullinsSekerka_sectoral_periodic_normalized m).2
  have hSdef (e : ℝ) : S e = R + e := by simp [S, hUnit]
  have hS0 : S 0 = R := by simp [S]
  have hs0 : s 0 = R := by simp [s]
  have hSc : ContinuousAt S 0 := by unfold S; fun_prop
  have hsmooth : DifferentiableAt ℝ s 0 := by unfold s; fun_prop
  have hsPos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < s e :=
    continuousAt_const.eventually_lt hsmooth.continuousAt (by simpa only [hs0] using hR)
  have hSPos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < S e :=
    continuousAt_const.eventually_lt hSc (by simpa only [hS0] using hR)
  have hBaseFinite (r : ℝ) (hr : r ≠ 0) :
      HasDerivAt base ((Δ - 2 * Γ / R) * R / r ^ 2) r :=
    mullinsSekerka_radialField_hasDerivAt Δ Γ R r hr
  have hA0 : A 0 = 0 := by
    have hB : base R = 2 * Γ / R := by
      unfold base mullinsSekerkaRadialField
      field_simp [hR.ne']
      ring
    have hκ0 : κ 0 = 2 / R := by
      simpa only [κ, zero_mul, add_zero] using additivityConstantChartCurvature R hR
    simp only [A, hκ0, hS0, hB]
    ring
  have hYsmooth : ContDiffAt ℝ 2 (Function.uncurry Y) (0, 0) := by
    have hPolar : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => 1 - z.1 ^ 2) (0, 0) := by fun_prop
    have hPolar0 : (fun z : ℝ × ℝ => 1 - z.1 ^ 2) (0, 0) ≠ 0 := by norm_num
    exact (hPolar.rpow_const_of_ne hPolar0).mul
      (show ContDiffAt ℝ 2 (fun z : ℝ × ℝ => Real.cos (((m : ℝ) + 1) * z.2)) (0, 0)
        by fun_prop)
  have hAd : DifferentiableAt ℝ A 0 := by
    have hκ := (mullinsSekerka_radial_chart_curvature_deriv R Y hR hYsmooth).differentiableAt
    have hBd : DifferentiableAt ℝ base (S 0) :=
      (hBaseFinite (S 0) (by simpa only [hS0] using hR.ne')).differentiableAt
    have hSd : DifferentiableAt ℝ S 0 := by unfold S; fun_prop
    change DifferentiableAt ℝ (fun e => Γ * κ e - base (S e)) 0
    exact (hκ.const_mul Γ).sub (hBd.comp 0 hSd)
  have hU (e r : ℝ) : U e r 0 0 = base r + F e r := by
    change base r + F e r * Y 0 0 = _
    rw [hUnit, mul_one]
  have hu (e r x y : ℝ) : u e r x y = base r + F e r * H x y := by
    unfold u
    rw [hU]
    ring
  have hRefDerivative : HasDerivAt gRef σ 0 := by
    have hSlopeX : deriv (fun x => Y x 0) 0 = 0 := by
      apply derivativeOfEvenAtZero
      intro x
      simp [Y, mullinsSekerkaSectoral]
    have hSlopeY : deriv (Y 0) 0 = 0 := by
      apply derivativeOfEvenAtZero
      intro y
      simp [Y, mullinsSekerkaSectoral, mul_neg, Real.cos_neg]
    have hActual := mullinsSekerka_sectoral_exterior_velocity_deriv m Δ Γ R 1 hm hR
    apply hActual.congr_of_eventuallyEq
    filter_upwards [hSPos] with e he
    have hNormal : mullinsSekerkaChartNormal (S e) 0 0 = ![0, 0, 1] := by
      simp [mullinsSekerkaChartNormal, Real.sqrt_sq he.le, he.ne']
    change gRef e = 1 * (mullinsSekerkaChartNormal (S e) (e * deriv (fun x => Y x 0) 0)
      (e * deriv (Y 0) 0) ⬝ᵥ ![mullinsSekerkaChartGradient U e (S e) 0,
        mullinsSekerkaChartGradient U e (S e) 1, gRef e])
    simp [hSlopeX, hSlopeY, hNormal]
  have hRad (e r b : ℝ) (hr : 0 < r) :
      derivWithin (fun t => base t + F e t * b) (Ici r) r =
        ((Δ - 2 * Γ / R) * R) / r ^ 2 +
          A e * (S e / r) ^ (m + 2) * (-((m : ℝ) + 2) / r) * b := by
    have hPower (t : ℝ) :
        (S e / t) ^ (m + 2) = (S e / r) ^ (m + 2) * (r / t) ^ (m + 2) := by
      rw [← mul_pow]
      congr 1
      by_cases ht : t = 0
      · simp [ht]
      · field_simp [ht, hr.ne']
    have heq : (fun t => base t + F e t * b) =
        fun t => base t + ((A e * (S e / r) ^ (m + 2)) * (r / t) ^ (m + 2)) * b := by
      funext t
      unfold F
      rw [hPower]
      ring
    have hd := (hBaseFinite r hr.ne').fun_add
      (((mullinsSekerka_exterior_mode_deriv m r hr).const_mul (A e * (S e / r) ^ (m + 2))).mul_const b)
    rw [heq, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici r)]
  let B (e : ℝ) := (S e / s e) ^ (m + 2)
  let errorAmp (e : ℝ) := c * A e * B e - A (c * e)
  let coeff (e : ℝ) := -((m : ℝ) + 2) / s e
  have hRefS (e : ℝ) : S (c * e) = s e := by
    rw [hSdef]
    change R + c * e = R + e * c
    rw [mul_comm c e]
  have hB0 : B 0 = 1 := by simp [B, hs0, hS0, hR.ne']
  have hsNe : s 0 ≠ 0 := by simpa only [hs0] using hR.ne'
  have hB : DifferentiableAt ℝ B 0 := by
    have hd : DifferentiableAt ℝ S 0 := by unfold S; fun_prop
    exact (hd.div hsmooth hsNe).pow (m + 2)
  have hError : HasDerivAt errorAmp 0 0 := by
    have hScale : HasDerivAt (fun e => c * e) c 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c
    have hComp := hAd.hasDerivAt.comp_of_eq 0 hScale (by simp)
    have h := (hAd.hasDerivAt.const_mul c |>.fun_mul hB.hasDerivAt).fun_sub hComp
    apply (show HasDerivAt errorAmp _ 0 from h).congr_deriv
    rw [hB0, hA0]
    ring
  have hError0 : errorAmp 0 = 0 := by simp [errorAmp, hA0]
  have hCoeff : DifferentiableAt ℝ coeff 0 := (differentiableAt_const _).div hsmooth hsNe
  have hGnear : g =ᶠ[𝓝 (0 : ℝ)] fun e => gRef (c * e) + errorAmp e * coeff e := by
    filter_upwards [hsPos] with e he
    have hgEq : g e = ((Δ - 2 * Γ / R) * R) / s e ^ 2 +
        A e * (S e / s e) ^ (m + 2) * coeff e * c := by
      unfold g coeff
      simp_rw [hu]
      exact hRad e (s e) c he
    have hgRefEq : gRef (c * e) = ((Δ - 2 * Γ / R) * R) / s e ^ 2 +
        A (c * e) * coeff e := by
      unfold gRef coeff
      simp_rw [hU, hRefS]
      have h := hRad (c * e) (s e) 1 he
      simpa [hRefS, he.ne'] using h
    rw [hgEq, hgRefEq]
    unfold errorAmp B
    ring
  have hg : HasDerivAt g (c * σ) 0 := by
    have hScale : HasDerivAt (fun e => c * e) c 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul c
    have hRefScaled := hRefDerivative.comp_of_eq 0 hScale (by simp)
    have hh := hRefScaled.fun_add (hError.fun_mul hCoeff.hasDerivAt)
    have hx := hh.congr_of_eventuallyEq hGnear
    simpa only [hError0, zero_mul, zero_add, add_zero, mul_comm c σ] using hx
  let p := deriv (fun x => H x 0) 0
  let q := deriv (H 0) 0
  have hx : DifferentiableAt ℝ (fun x => H x 0) 0 :=
    polynomialChartDifferentiable Q P (fun t => t) (fun _ => 0)
      differentiableAt_id (differentiableAt_const _) rfl rfl
  have hy : DifferentiableAt ℝ (H 0) 0 :=
    polynomialChartDifferentiable Q P (fun _ => 0) (fun t => t)
      (differentiableAt_const _) differentiableAt_id rfl rfl
  have hGradX (e : ℝ) : mullinsSekerkaChartGradient u e (s e) 0 = F e (s e) * p / s e := by
    change deriv (fun x => u e (s e) x 0) 0 / s e = _
    simp_rw [hu]
    rw [(hx.hasDerivAt.const_mul (F e (s e)) |>.const_add (base (s e))).deriv]
  have hGradY (e : ℝ) : mullinsSekerkaChartGradient u e (s e) 1 = F e (s e) * q / s e := by
    change deriv (fun y => u e (s e) 0 y) 0 / s e = _
    simp_rw [hu]
    rw [(hy.hasDerivAt.const_mul (F e (s e)) |>.const_add (base (s e))).deriv]
  have hFc : ContinuousAt (fun e => F e (s e)) 0 := hAd.continuousAt.mul hB.continuousAt
  have hGradXc : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (s e) 0) 0 := by
    simpa only [hGradX] using (hFc.mul_const p).div₀ hsmooth.continuousAt hsNe
  have hGradYc : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (s e) 1) 0 := by
    simpa only [hGradY] using (hFc.mul_const q).div₀ hsmooth.continuousAt hsNe
  have hGradX0 : mullinsSekerkaChartGradient u 0 R 0 = 0 := by
    rw [← hs0, hGradX]
    simp [F, hA0]
  have hGradY0 : mullinsSekerkaChartGradient u 0 R 1 = 0 := by
    rw [← hs0, hGradY]
    simp [F, hA0]
  have hVel := mullinsSekerka_chart_normal_flux_deriv R c p q _ hR
    (fun _ => 0) (fun _ => 0) g (differentiableAt_const _) (differentiableAt_const _) rfl rfl hg
  have hSlice : HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M H (fun e r _ _ => u e r 0 0))
      (c * mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
    have hd := (hVel.const_mul M).congr_deriv
      (show M * (c * σ) = c * mullinsSekerkaModeGrowth m Δ Γ R M by
        unfold σ mullinsSekerkaModeGrowth
        ring)
    change HasDerivAt
      (fun e => mullinsSekerkaMovingExteriorVelocity R M H (fun t r _ _ => u t r 0 0) e) _ 0
    simpa [mullinsSekerkaMovingExteriorVelocity, mullinsSekerkaChartGradient, s, g, p, q, c] using hd
  have hd := (mullinsSekerka_exterior_velocity_radial_slice_deriv_iff R M H u _ hR hGradX0 hGradY0
    hGradXc hGradYc).mpr hSlice
  change HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M H u) _ 0
  simpa only [c, H, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, Real.sqrt_one] using hd

/-- Finite sums stay in the same harmonic degree and their physical
normal-velocity derivative is the sum of their individual responses. -/
theorem mullinsSekerka_finite_same_degree_frame_additivity
    {ι : Type*} (m : ℕ) (Δ Γ R M : ℝ) (Q : Rotation)
    (s : Finset ι) (w : ι → ℝ) (P : ι → Poly3) (hm : 0 < m) (hR : 0 < R)
    (hDegree : ∀ i ∈ s, P i ∈ harmonicHomogeneousSubmodule (m + 1)) :
    let total := ∑ i ∈ s, w i • P i
    total ∈ harmonicHomogeneousSubmodule (m + 1) ∧
    HasDerivAt (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q total)
      (∑ i ∈ s, w i * deriv (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q (P i)) 0) 0 := by
  let total := ∑ i ∈ s, w i • P i
  let eval := MvPolynomial.eval (Q (WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ))).ofLp
  let σ := mullinsSekerkaModeGrowth m Δ Γ R M
  refine ⟨Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (hDegree i hi)), ?_⟩
  have hsum : eval total * σ =
      ∑ i ∈ s, w i * deriv (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q (P i)) 0 := by
    calc
      eval total * σ = (∑ i ∈ s, w i * eval (P i)) * σ := by
        simp [total, eval, map_sum, MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul]
      _ = ∑ i ∈ s, w i * deriv (mullinsSekerkaSectoralKernelFrameVelocity m Δ Γ R M Q (P i)) 0 := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [(mullinsSekerka_sectoral_kernel_frame_deriv m Δ Γ R M Q (P i) hm hR).deriv]
        simp only [eval, σ, mul_assoc]
  exact (mullinsSekerka_sectoral_kernel_frame_deriv m Δ Γ R M Q total hm hR).congr_deriv hsum

end Coelestis.Microstructure
