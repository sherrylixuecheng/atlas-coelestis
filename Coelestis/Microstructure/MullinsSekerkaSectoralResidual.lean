import Coelestis.Microstructure.MullinsSekerkaExteriorThreshold

/-!
# MK-12 · First-order Gibbs–Thomson residual at every nonpolar sectoral point

Mullins and Sekerka (1963), `mullins1963morphological`,
doi:10.1063/1.1702607, supply the one-sided quasistatic setting.
The local orthonormal radial chart is rotated to the selected point
before computing exact radial-graph curvature. Its diagonal Hessian
trace realizes the spherical angular Laplacian of the sectoral mode.

For the same exterior field whose amplitude is fixed at the reference
equator, the Gibbs–Thomson residual at each nonpolar point has zero
first variation. The result concerns the frozen reference sphere and
linearization in the shape parameter.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- Pull back the sectoral field to the outward orthonormal radial chart at
spherical coordinates `a = cos θ`, `b = φ`, with `|a| < 1`. -/
noncomputable def mullinsSekerkaSectoralLocalProfile (m : ℕ) (a b x y : ℝ) : ℝ :=
  let ρ := Real.sqrt (1 - a ^ 2)
  let z := Real.sqrt (1 - x ^ 2 - y ^ 2)
  mullinsSekerkaSectoral m (a * z - ρ * x) (b + Real.arctan (y / (ρ * z + a * x)))

/-- Gibbs–Thomson residual of the sectoral exterior field evaluated at the
displaced interface at a nonpolar point. -/
noncomputable def mullinsSekerkaSectoralGibbsThomsonResidual
    (m : ℕ) (Δ Γ R a b e : ℝ) : ℝ :=
  let Y := mullinsSekerkaSectoral m
  let H := mullinsSekerkaSectoralLocalProfile m a b
  mullinsSekerkaSectoralExteriorField m Δ Γ R e (R + e * Y a b) a b -
    Γ * mullinsSekerkaRadialChartCurvature (fun x y => R + e * H x y)

private theorem chartSecondDerivative (f : ℝ → ℝ) :
    iteratedDeriv 2 f = deriv (deriv f) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private theorem chartProductSecond {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun t => f t * g t) 0 =
      iteratedDeriv 2 f 0 * g 0 + 2 * deriv f 0 * deriv g 0 + f 0 * iteratedDeriv 2 g 0 := by
  rw [iteratedDeriv_fun_mul hf hg]
  norm_num [Finset.sum_range_succ, iteratedDeriv_one]
  ring

private theorem chartHeightJet :
    let z := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    ContDiffAt ℝ 2 z 0 ∧ deriv z 0 = 0 ∧ iteratedDeriv 2 z 0 = -1 := by
  let f := fun t : ℝ => 1 - t ^ 2
  have hf : ContDiffAt ℝ 2 f 0 := by unfold f; fun_prop
  have hf0 : f 0 = 1 := by simp [f]
  have hf0ne : f 0 ≠ 0 := by rw [hf0]; norm_num
  have hf₁' : HasDerivAt f 0 0 := by
    simpa [f, Pi.pow_apply] using (((hasDerivAt_id' (0 : ℝ)).pow 2).const_sub 1)
  have hf₂ : iteratedDeriv 2 f 0 = -2 := by
    unfold f
    rw [iteratedDeriv_const_sub (by decide : 0 < (2 : ℕ))]
    norm_num [iteratedDeriv_pow]
  have hSqrt : ContDiffAt ℝ 2 Real.sqrt (f 0) := Real.contDiffAt_sqrt hf0ne
  refine ⟨hf.sqrt hf0ne, (hf₁'.sqrt hf0ne).deriv.trans (by simp), ?_⟩
  change iteratedDeriv 2 (Real.sqrt ∘ f) 0 = _
  rw [iteratedDeriv_comp_two hSqrt hf, hf₁'.deriv, hf₂, hf0,
    (Real.hasDerivAt_sqrt (show (1 : ℝ) ≠ 0 by norm_num)).deriv]
  norm_num

private theorem sectoralAngularProduct (m : ℕ) (a b : ℝ) (ha : 0 < 1 - a ^ 2) :
    let p := fun t : ℝ => (1 - t ^ 2) ^ (((m : ℝ) + 1) / 2)
    let q := fun t : ℝ => Real.cos (((m : ℝ) + 1) * t)
    mullinsSekerkaAngularLaplace (mullinsSekerkaSectoral m) a b =
      ((1 - a ^ 2) * iteratedDeriv 2 p a - 2 * a * deriv p a) * q b +
        (1 - a ^ 2)⁻¹ * (p a * iteratedDeriv 2 q b) := by
  let p := fun t : ℝ => (1 - t ^ 2) ^ (((m : ℝ) + 1) / 2)
  let q := fun t : ℝ => Real.cos (((m : ℝ) + 1) * t)
  have hp : ContDiffAt ℝ 2 p a := by
    exact (show ContDiffAt ℝ 2 (fun t : ℝ => 1 - t ^ 2) a by fun_prop).rpow_const_of_ne ha.ne'
  have hdp := ((hp.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  have hw : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * a) a := by
    simpa [Pi.pow_apply] using (((hasDerivAt_id' a).pow 2).const_sub 1)
  change deriv (fun t => (1 - t ^ 2) * deriv (fun w => p w * q b) t) a +
    (1 - a ^ 2)⁻¹ * deriv (deriv (fun t => p a * q t)) b = _
  rw [deriv_mul_const_field', deriv_const_mul_field', deriv_const_mul_field]
  rw [show (fun t => (1 - t ^ 2) * (deriv p t * q b)) =
      (fun t => ((1 - t ^ 2) * deriv p t) * q b) by funext t; ring]
  rw [((hw.fun_mul hdp).mul_const (q b)).deriv, chartSecondDerivative, chartSecondDerivative]
  ring

set_option maxHeartbeats 600000 in
/-- The two orthonormal chart directions reproduce the angular Laplacian. -/
theorem mullinsSekerka_sectoral_local_chart_laplace (m : ℕ) (a b : ℝ)
    (ha : 0 < 1 - a ^ 2) :
    let H := mullinsSekerkaSectoralLocalProfile m a b
    ContDiffAt ℝ 2 (Function.uncurry H) (0, 0) ∧
    H 0 0 = mullinsSekerkaSectoral m a b ∧
    iteratedDeriv 2 (fun x => H x 0) 0 + iteratedDeriv 2 (H 0) 0 =
      mullinsSekerkaAngularLaplace (mullinsSekerkaSectoral m) a b := by
  let H := mullinsSekerkaSectoralLocalProfile m a b
  let ρ := Real.sqrt (1 - a ^ 2)
  let z (t : ℝ) := Real.sqrt (1 - t ^ 2)
  let p (t : ℝ) := (1 - t ^ 2) ^ (((m : ℝ) + 1) / 2)
  let q (t : ℝ) := Real.cos (((m : ℝ) + 1) * t)
  let ux (t : ℝ) := a * z t - ρ * t
  let uy (t : ℝ) := a * z t
  let tφ (t : ℝ) := t / (ρ * z t)
  let vy (t : ℝ) := b + Real.arctan (tφ t)
  have hρ : 0 < ρ := Real.sqrt_pos.2 ha
  have hρSq : ρ ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.le
  obtain ⟨hz, hz₁, hz₂⟩ := chartHeightJet
  change ContDiffAt ℝ 2 z 0 at hz
  change deriv z 0 = 0 at hz₁
  change iteratedDeriv 2 z 0 = -1 at hz₂
  have hz0 : z 0 = 1 := by simp [z]
  have hp : ContDiffAt ℝ 2 p a :=
    (show ContDiffAt ℝ 2 (fun t : ℝ => 1 - t ^ 2) a by fun_prop).rpow_const_of_ne ha.ne'
  have hq : ContDiff ℝ 2 q := by unfold q; fun_prop
  have hx0 : ux 0 = a := by simp [ux, hz0]
  have hy0 : uy 0 = a := by simp [uy, hz0]
  have hx : ContDiffAt ℝ 2 ux 0 := by unfold ux; fun_prop
  have hy : ContDiffAt ℝ 2 uy 0 := by unfold uy; fun_prop
  have hx₁ : deriv ux 0 = -ρ := by
    have hdz := (hz.differentiableAt (by decide)).hasDerivAt
    simpa [ux, hz₁] using (hdz.const_mul a |>.fun_sub
      ((hasDerivAt_id' (0 : ℝ)).const_mul ρ)).deriv
  have hy₁ : deriv uy 0 = 0 := by simp [uy, deriv_const_mul_field, hz₁]
  have hLinear : ContDiffAt ℝ 2 (fun t : ℝ => ρ * t) 0 := by fun_prop
  have hScaledHeight (c : ℝ) : ContDiffAt ℝ 2 (fun t => c * z t) 0 := by fun_prop
  have hLinearDeriv : deriv (fun t : ℝ => ρ * t) = fun _ => ρ := by
    funext t
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul ρ).deriv
  have hx₂ : iteratedDeriv 2 ux 0 = -a := by
    change iteratedDeriv 2 ((fun t => a * z t) - (fun t : ℝ => ρ * t)) 0 = _
    rw [iteratedDeriv_sub (hScaledHeight a) hLinear, chartSecondDerivative (fun t : ℝ => ρ * t),
      hLinearDeriv, deriv_const]
    norm_num [iteratedDeriv_const_mul_field, hz₂]
  have hy₂ : iteratedDeriv 2 uy 0 = -a := by
    simp [uy, iteratedDeriv_const_mul_field, hz₂]
  have hDen := hScaledHeight ρ
  have hDenNe : ρ * z 0 ≠ 0 := by simpa [hz0] using hρ.ne'
  have hArg0 : tφ 0 = 0 := by simp [tφ]
  have hArg : ContDiffAt ℝ 2 tφ 0 := (contDiffAt_id (x := (0 : ℝ))).div hDen hDenNe
  have hArg₁ : deriv tφ 0 = ρ⁻¹ := by
    have h := (hasDerivAt_id' (0 : ℝ)).fun_div
      ((hDen.differentiableAt (by decide)).hasDerivAt) hDenNe
    simpa [tφ, hz0, pow_two, hρ.ne', div_eq_mul_inv] using h.deriv
  have hArg₂ : iteratedDeriv 2 tφ 0 = 0 := by
    have hInv : ContDiffAt ℝ 2 (fun t => (ρ * z t)⁻¹) 0 := hDen.inv hDenNe
    have hInv₁ : deriv (fun t => (ρ * z t)⁻¹) 0 = 0 := by
      have hDerivDen : HasDerivAt (fun t => ρ * z t) 0 0 := by
        simpa only [hz₁, mul_zero] using (hz.differentiableAt (by decide)).hasDerivAt.const_mul ρ
      exact ((hDerivDen.inv hDenNe).congr_deriv (by simp)).deriv
    change iteratedDeriv 2 (fun t => t / (ρ * z t)) 0 = 0
    simp only [div_eq_mul_inv]
    rw [chartProductSecond (show ContDiffAt ℝ 2 (fun t : ℝ => t) 0 by fun_prop) hInv, hInv₁]
    norm_num [iteratedDeriv_fun_id, deriv_id'']
  have hv0 : vy 0 = b := by simp [vy, hArg0]
  have hv : ContDiffAt ℝ 2 vy 0 := by
    have hAtan := hArg.arctan
    unfold vy
    fun_prop
  have hv₁ : deriv vy 0 = ρ⁻¹ := by
    have hd := (Real.hasDerivAt_arctan (tφ 0)).comp 0
      (hArg.differentiableAt (by decide)).hasDerivAt
    simpa [vy, Function.comp_def, hArg0, hArg₁] using (hd.const_add b).deriv
  have hv₂ : iteratedDeriv 2 vy 0 = 0 := by
    have hAtan₂ : iteratedDeriv 2 Real.arctan 0 = 0 := by
      rw [chartSecondDerivative, Real.deriv_arctan]
      simp [one_div]
    change iteratedDeriv 2 (fun t => b + (Real.arctan ∘ tφ) t) 0 = _
    rw [iteratedDeriv_const_add (by decide : 0 < (2 : ℕ)),
      iteratedDeriv_comp_two Real.contDiff_arctan.contDiffAt hArg, hArg0, hArg₂, hAtan₂]
    ring
  have hSmooth : ContDiffAt ℝ 2 (Function.uncurry H) (0, 0) := by
    let Z (w : ℝ × ℝ) := Real.sqrt (1 - w.1 ^ 2 - w.2 ^ 2)
    let U (w : ℝ × ℝ) := a * Z w - ρ * w.1
    let V (w : ℝ × ℝ) := b + Real.arctan (w.2 / (ρ * Z w + a * w.1))
    have hZ : ContDiffAt ℝ 2 Z (0, 0) :=
      (show ContDiffAt ℝ 2 (fun w : ℝ × ℝ => 1 - w.1 ^ 2 - w.2 ^ 2) (0, 0) by
        fun_prop).sqrt (by norm_num)
    have hU : ContDiffAt ℝ 2 U (0, 0) := by unfold U; fun_prop
    have hV : ContDiffAt ℝ 2 V (0, 0) := by
      have hDen0 : (fun w : ℝ × ℝ => ρ * Z w + a * w.1) (0, 0) ≠ 0 := by
        simpa [Z] using hρ.ne'
      have hRatio : ContDiffAt ℝ 2 (fun w : ℝ × ℝ => w.2 / (ρ * Z w + a * w.1)) (0, 0) := by
        fun_prop
      have hAtan := hRatio.arctan
      unfold V
      fun_prop
    have hU0 : U (0, 0) = a := by simp [U, Z]
    have hp' : ContDiffAt ℝ 2 p (U (0, 0)) := hU0.symm ▸ hp
    change ContDiffAt ℝ 2 (fun w => (p ∘ U) w * (q ∘ V) w) (0, 0)
    exact (hp'.comp (0, 0) hU).mul (hq.contDiffAt.comp (0, 0) hV)
  refine ⟨hSmooth, by simp [mullinsSekerkaSectoralLocalProfile], ?_⟩
  change iteratedDeriv 2 (fun x => H x 0) 0 + iteratedDeriv 2 (H 0) 0 = _
  have hXProfile : (fun x => H x 0) = fun x => (p ∘ ux) x * q b := by
    funext x
    simp [H, mullinsSekerkaSectoralLocalProfile, mullinsSekerkaSectoral, p, q, ux, z, ρ]
  have hYProfile : H 0 = fun y => (p ∘ uy) y * (q ∘ vy) y := by
    funext y
    simp [H, mullinsSekerkaSectoralLocalProfile, mullinsSekerkaSectoral, p, q, uy, vy, tφ, z, ρ]
  have hpx : ContDiffAt ℝ 2 p (ux 0) := hx0.symm ▸ hp
  have hpy : ContDiffAt ℝ 2 p (uy 0) := hy0.symm ▸ hp
  have hyFirst : deriv (p ∘ uy) 0 = 0 := by
    rw [deriv_comp 0 (hpy.differentiableAt (by decide)) (hy.differentiableAt (by decide)), hy₁, mul_zero]
  rw [hXProfile, hYProfile, iteratedDeriv_mul_const_field,
    chartProductSecond (hpy.comp 0 hy) (hq.contDiffAt.comp 0 hv), hyFirst]
  rw [show (p ∘ uy) 0 = p a from congrArg p hy0, show (q ∘ vy) 0 = q b from congrArg q hv0]
  rw [iteratedDeriv_comp_two hpx hx, iteratedDeriv_comp_two hpy hy,
    iteratedDeriv_comp_two hq.contDiffAt hv]
  have hAngular : mullinsSekerkaAngularLaplace (mullinsSekerkaSectoral m) a b =
      ((1 - a ^ 2) * iteratedDeriv 2 p a - 2 * a * deriv p a) * q b +
        (1 - a ^ 2)⁻¹ * (p a * iteratedDeriv 2 q b) := sectoralAngularProduct m a b ha
  rw [hAngular]
  simp only [hx0, hx₁, hx₂, hy0, hy₁, hy₂, hv0, hv₁, hv₂, neg_sq, hρSq,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, zero_add, add_zero]
  rw [inv_pow, hρSq]
  ring

private theorem residualConstantChartCurvature (R : ℝ) (hR : 0 < R) :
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

set_option maxHeartbeats 600000 in
/-- The reference-equator amplitude cancels first-order Gibbs–Thomson
residual at every nonpolar point of the same sectoral disturbance. -/
theorem mullinsSekerka_sectoral_gibbs_thomson_first_variation
    (m : ℕ) (Δ Γ R a b : ℝ) (hm : 0 < m) (hR : 0 < R) (ha : 0 < 1 - a ^ 2) :
    HasDerivAt (mullinsSekerkaSectoralGibbsThomsonResidual m Δ Γ R a b) 0 0 := by
  let Y := mullinsSekerkaSectoral m
  let H := mullinsSekerkaSectoralLocalProfile m a b
  let s₀ (e : ℝ) := R + e * Y 0 0
  let s (e : ℝ) := R + e * Y a b
  let κ₀ (e : ℝ) := mullinsSekerkaRadialChartCurvature (fun x y => R + e * Y x y)
  let κ (e : ℝ) := mullinsSekerkaRadialChartCurvature (fun x y => R + e * H x y)
  let base := mullinsSekerkaRadialField Δ Γ R
  let A (e : ℝ) := Γ * κ₀ e - base (s₀ e)
  let L := (m : ℝ) * ((m : ℝ) + 3) / R ^ 2
  let G := mullinsSekerkaBaseGradient Δ Γ R
  have hUnit : Y 0 0 = 1 := (mullinsSekerka_sectoral_periodic_normalized m).2
  obtain ⟨hSmooth, hVal, hLap⟩ := mullinsSekerka_sectoral_local_chart_laplace m a b ha
  have hShape :
      iteratedDeriv 2 (fun x => H x 0) 0 + iteratedDeriv 2 (H 0) 0 =
      -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y a b :=
    hLap.trans (mullinsSekerka_sectoral_eigenvalue m hm a b ha)
  have hCurv : HasDerivAt κ (L * Y a b) 0 := by
    apply (mullinsSekerka_radial_chart_curvature_deriv R H hR hSmooth).congr_deriv
    rw [show H 0 0 = Y a b from hVal]
    have hNumerator : -(2 * Y a b + iteratedDeriv 2 (fun x => H x 0) 0 +
        iteratedDeriv 2 (H 0) 0) = (m : ℝ) * ((m : ℝ) + 3) * Y a b := by
      linear_combination -hShape
    rw [hNumerator]
    dsimp only [L]
    ring
  have hSmooth₀ : ContDiffAt ℝ 2 (Function.uncurry Y) (0, 0) := by
    have hPolar : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => 1 - z.1 ^ 2) (0, 0) := by fun_prop
    have hPolar0 : (fun z : ℝ × ℝ => 1 - z.1 ^ 2) (0, 0) ≠ 0 := by norm_num
    exact (hPolar.rpow_const_of_ne hPolar0).mul
      (show ContDiffAt ℝ 2 (fun z : ℝ × ℝ => Real.cos (((m : ℝ) + 1) * z.2)) (0, 0)
        by fun_prop)
  have hShape₀ : iteratedDeriv 2 (fun x => Y x 0) 0 + iteratedDeriv 2 (Y 0) 0 =
      -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y 0 0 := by
    have hEq : mullinsSekerkaAngularLaplace Y 0 0 =
        iteratedDeriv 2 (fun x => Y x 0) 0 + iteratedDeriv 2 (Y 0) 0 := by
      rw [sectoralAngularProduct m 0 0 (by norm_num)]
      unfold Y mullinsSekerkaSectoral
      simp
    rw [← hEq]
    exact mullinsSekerka_sectoral_eigenvalue m hm 0 0 (by norm_num)
  have hCurv₀ : HasDerivAt κ₀ L 0 := by
    apply (mullinsSekerka_radial_chart_curvature_deriv R Y hR hSmooth₀).congr_deriv
    have hh : -(2 * Y 0 0 + iteratedDeriv 2 (fun x => Y x 0) 0 +
        iteratedDeriv 2 (Y 0) 0) = (m : ℝ) * ((m : ℝ) + 3) := by
      rw [hUnit] at hShape₀ ⊢
      linear_combination -hShape₀
    rw [hh]
  have hBase : HasDerivAt base G R := by
    apply (mullinsSekerka_radialField_hasDerivAt Δ Γ R R hR.ne').congr_deriv
    unfold G mullinsSekerkaBaseGradient
    field_simp [hR.ne']
  have hS (y : ℝ) : HasDerivAt (fun e => R + e * y) y 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const y).const_add R
  have hBaseShift (y : ℝ) : HasDerivAt (fun e => base (R + e * y)) (G * y) 0 :=
    hBase.comp_of_eq 0 (hS y) (by simp)
  have hA : HasDerivAt A (Γ * L - G) 0 := by
    simpa only [A, s₀, hUnit, mul_one] using (hCurv₀.const_mul Γ).fun_sub (hBaseShift (Y 0 0))
  have hA0 : A 0 = 0 := by
    have hBase0 : base R = 2 * Γ / R := by
      unfold base mullinsSekerkaRadialField
      field_simp [hR.ne']
      ring
    have hCurvBase : κ₀ 0 = 2 / R := by
      simpa only [κ₀, zero_mul, add_zero] using residualConstantChartCurvature R hR
    simp only [A, hCurvBase, s₀, zero_mul, add_zero, hBase0]
    ring
  let P (e : ℝ) := (s₀ e / s e) ^ (m + 2)
  have hP0 : P 0 = 1 := by simp [P, s₀, s, hR.ne']
  have hP : DifferentiableAt ℝ P 0 := by
    have hS₀ := (hS (Y 0 0)).differentiableAt
    have hS₁ := (hS (Y a b)).differentiableAt
    have hsNe : s 0 ≠ 0 := by simpa [s] using hR.ne'
    exact (hS₀.div hS₁ hsNe).pow (m + 2)
  have hPerturb := (hA.fun_mul hP.hasDerivAt).mul_const (Y a b)
  have hSum := (hBaseShift (Y a b)).fun_add hPerturb
  have hResidual := hSum.fun_sub (hCurv.const_mul Γ)
  change HasDerivAt (fun e => (base (s e) + (A e * P e) * Y a b) - Γ * κ e) 0 0
  apply hResidual.congr_deriv
  rw [hP0, hA0]
  ring

end Coelestis.Microstructure
