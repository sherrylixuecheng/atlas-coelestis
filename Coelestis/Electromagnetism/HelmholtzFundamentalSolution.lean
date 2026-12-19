import Mathlib

/-!
# EL-10 · Fundamental solution of the three-dimensional Helmholtz operator

Infrastructure for the Kirchhoff boundary integral (EL-10). The outgoing Green function
`G(x) = e^{ik|x|} / (4π|x|)` on `ℝ³` (`EuclideanSpace ℝ (Fin 3)`, Lebesgue measure `volume`)
is a fundamental solution of `Δ + k²` in the sense of distributions:

  `∫ G(x) (Δφ(x) + k² φ(x)) dx = -φ(0)`

for every complex-valued test function `φ` that is `C²` with compact support.

Setting and assumptions.
* The wavenumber `k` is real. Complex `k` (absorbing media) is not covered.
* `Δ` is written concretely as `coordLaplacian3`, the sum of the three second partial
  derivatives along the standard basis `EuclideanSpace.single i 1`. For `C²` functions it
  agrees with Mathlib's `Laplacian.laplacian` (`coordLaplacian3_eq_laplacian`), and the
  identity is also stated with Mathlib's Laplacian.
* `G 0 = 0` by Lean's division convention; this single point has measure zero.
* The test function needs only `ContDiff ℝ 2` and `HasCompactSupport`; smoothness of
  higher order is not used.

Also stated: `G` solves `ΔG + k²G = 0` at every `x ≠ 0`; `G ψ` is integrable for continuous
compactly supported `ψ` (local integrability of `G`); and the Newtonian case `k = 0`,
`∫ Δφ / (4π|x|) = -φ(0)`.

Proof sketch (proof file). Regularize `G_ε(x) = e^{ik s}/(4π s)` with `s = √(|x|² + ε²)`.
For a radial function `H(|x|²)` the coordinate Laplacian is `4|x|² H'' + 6 H'`, which gives
`(Δ + k²) G_ε = -ε² e^{iks} (3 - 3iks - k²s²) / (4π s⁵)` everywhere. Two integrations by
parts per coordinate (Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) move
`Δ + k²` from `φ` to `G_ε`. Rescaling `x = ε y` turns the right side into an integral that
converges by dominated convergence to `-φ(0) · (3/4π) ∫ (1+|y|²)^{-5/2} dy = -φ(0)`; the
last integral is computed in polar form with `integral_fun_norm_addHaar` and the volume of
the unit ball. On the left, `G_ε φ → G φ` by dominated convergence with the locally
integrable bound `|ψ(x)| / (4π|x|)`.

Not covered: Green's second identity on a domain with an excised ball, surface (sphere)
integrals and flux limits, the Kirchhoff boundary integral itself, the Sommerfeld radiation
condition, and uniqueness of the outgoing fundamental solution.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open MeasureTheory Filter Real Set
open scoped Topology RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Laplacian as the sum of the three second partial derivatives. -/
noncomputable def coordLaplacian3 (φ : E3 → ℂ) (x : E3) : ℂ :=
  ∑ i : Fin 3, fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i (1 : ℝ))) x
    (EuclideanSpace.single i (1 : ℝ))

/-- The outgoing Green function `e^{ik|x|} / (4π|x|)` of `Δ + k²` on `ℝ³`. -/
noncomputable def helmholtzGreen3 (k : ℝ) (x : E3) : ℂ :=
  Complex.exp (Complex.I * k * ‖x‖) / (4 * π * ‖x‖)

namespace HelmholtzFundamental

/-- Directional derivative of a radial function `y ↦ H (‖y‖²)`. -/
theorem radial_hasFDerivAt (H H1 : ℝ → ℂ) (x : E3) (hH : HasDerivAt H (H1 (‖x‖ ^ 2)) (‖x‖ ^ 2)) :
    HasFDerivAt (fun y : E3 => H (‖y‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (H1 (‖x‖ ^ 2))).comp
        ((2:ℕ) • innerSL ℝ x)) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  exact hH.hasFDerivAt.comp x h

theorem radial_fderiv_apply (H H1 : ℝ → ℂ) (x v : E3)
    (hH : HasDerivAt H (H1 (‖x‖ ^ 2)) (‖x‖ ^ 2)) :
    fderiv ℝ (fun y : E3 => H (‖y‖ ^ 2)) x v = ((2 * ⟪x, v⟫ : ℝ) : ℂ) * H1 (‖x‖ ^ 2) := by
  rw [(radial_hasFDerivAt H H1 x hH).fderiv]
  simp [innerSL_apply_apply]
  ring

theorem radial_second_apply (H H1 H2 : ℝ → ℂ) (a : ℝ)
    (hH : ∀ t, a < t → HasDerivAt H (H1 t) t) (hH1 : ∀ t, a < t → HasDerivAt H1 (H2 t) t)
    (x v : E3) (hx : a < ‖x‖ ^ 2) :
    fderiv ℝ (fun y : E3 => fderiv ℝ (fun z : E3 => H (‖z‖ ^ 2)) y v) x v =
      ((4 * ⟪x, v⟫ ^ 2 : ℝ) : ℂ) * H2 (‖x‖ ^ 2) + ((2 * ‖v‖ ^ 2 : ℝ) : ℂ) * H1 (‖x‖ ^ 2) := by
  have hOpen : IsOpen {y : E3 | a < ‖y‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have hEq : (fun y : E3 => fderiv ℝ (fun z : E3 => H (‖z‖ ^ 2)) y v) =ᶠ[𝓝 x]
      (fun y : E3 => ((2 * ⟪y, v⟫ : ℝ) : ℂ) * H1 (‖y‖ ^ 2)) := by
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact radial_fderiv_apply H H1 y v (hH _ hy)
  rw [hEq.fderiv_eq]
  have hLin : HasFDerivAt (fun y : E3 => ((2 * ⟪y, v⟫ : ℝ) : ℂ))
      ((Complex.ofRealCLM.comp ((2:ℝ) • innerSL ℝ v))) x := by
    have := ((2:ℝ) • innerSL ℝ v).hasFDerivAt (x := x)
    have h2 := (Complex.ofRealCLM.hasFDerivAt (x := ((2:ℝ) • innerSL ℝ v) x)).comp x this
    convert h2 using 1
    ext y
    simp [real_inner_comm]
  have hR := radial_hasFDerivAt H1 H2 x (hH1 _ hx)
  have hM : HasFDerivAt (fun y : E3 => ((2 * ⟪y, v⟫ : ℝ) : ℂ) * H1 (‖y‖ ^ 2)) _ x := hLin.mul hR
  rw [hM.fderiv]
  simp [innerSL_apply_apply]
  ring


/-- regularized radius as a complex number -/
noncomputable def regS (ε t : ℝ) : ℂ := ((√(t + ε ^ 2) : ℝ) : ℂ)

noncomputable def regH (k ε t : ℝ) : ℂ :=
  Complex.exp (Complex.I * k * regS ε t) / (4 * π * regS ε t)

noncomputable def regH1 (k ε t : ℝ) : ℂ :=
  Complex.exp (Complex.I * k * regS ε t) * (Complex.I * k * regS ε t - 1) /
    (8 * π * regS ε t ^ 3)

noncomputable def regH2 (k ε t : ℝ) : ℂ :=
  Complex.exp (Complex.I * k * regS ε t) *
    (3 - 3 * Complex.I * k * regS ε t - k ^ 2 * regS ε t ^ 2) / (16 * π * regS ε t ^ 5)

theorem regS_hasDerivAt (ε t : ℝ) (ht : -ε ^ 2 < t) :
    HasDerivAt (regS ε) (1 / (2 * regS ε t)) t := by
  have hpos : 0 < t + ε ^ 2 := by linarith
  have h := ((hasDerivAt_id' t).add_const (ε ^ 2)).sqrt hpos.ne'
  have h2 := h.ofReal_comp
  unfold regS
  convert h2 using 1
  push_cast
  ring

theorem regS_ne_zero (ε t : ℝ) (ht : -ε ^ 2 < t) : regS ε t ≠ 0 := by
  unfold regS
  have hpos : 0 < t + ε ^ 2 := by linarith
  exact_mod_cast (Real.sqrt_pos.2 hpos).ne'

theorem regH_hasDerivAt (k ε t : ℝ) (ht : -ε ^ 2 < t) :
    HasDerivAt (regH k ε) (regH1 k ε t) t := by
  have hs := regS_hasDerivAt ε t ht
  have hne := regS_ne_zero ε t ht
  have hE := ((hs.const_mul (Complex.I * k)).cexp)
  have hD := (hs.const_mul (4 * (π : ℂ)))
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hden : (4 * π * regS ε t : ℂ) ≠ 0 := by
    simp [hne, hπ]
  have h := hE.div hD hden
  unfold regH regH1
  convert h using 1
  field_simp
  ring

theorem regH1_hasDerivAt (k ε t : ℝ) (ht : -ε ^ 2 < t) :
    HasDerivAt (regH1 k ε) (regH2 k ε t) t := by
  have hs := regS_hasDerivAt ε t ht
  have hne := regS_ne_zero ε t ht
  have hE := ((hs.const_mul (Complex.I * k)).cexp)
  have hP := ((hs.const_mul (Complex.I * k)).sub_const 1)
  have hD := ((hs.pow 3).const_mul (8 * (π : ℂ)))
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hden : (8 * π * regS ε t ^ 3 : ℂ) ≠ 0 := by
    simp [hne, hπ]
  have h := (hE.mul hP).div hD hden
  unfold regH1 regH2
  convert h using 1
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring_nf


theorem coordLaplacian3_radial (H H1 H2 : ℝ → ℂ) (a : ℝ)
    (hH : ∀ t, a < t → HasDerivAt H (H1 t) t) (hH1 : ∀ t, a < t → HasDerivAt H1 (H2 t) t)
    (x : E3) (hx : a < ‖x‖ ^ 2) :
    coordLaplacian3 (fun y => H (‖y‖ ^ 2)) x =
      4 * ((‖x‖ ^ 2 : ℝ) : ℂ) * H2 (‖x‖ ^ 2) + 6 * H1 (‖x‖ ^ 2) := by
  unfold coordLaplacian3
  simp only [radial_second_apply H H1 H2 a hH hH1 x _ hx, EuclideanSpace.inner_single_right,
    PiLp.norm_single, Fin.sum_univ_three]
  rw [EuclideanSpace.real_norm_sq_eq x, Fin.sum_univ_three]
  simp
  ring

noncomputable def regGreen (k ε : ℝ) (x : E3) : ℂ := regH k ε (‖x‖ ^ 2)

noncomputable def regK (k ε : ℝ) (x : E3) : ℂ :=
  -((ε ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * k * regS ε (‖x‖ ^ 2)) *
    (3 - 3 * Complex.I * k * regS ε (‖x‖ ^ 2) - k ^ 2 * regS ε (‖x‖ ^ 2) ^ 2) /
      (4 * π * regS ε (‖x‖ ^ 2) ^ 5)

theorem helmholtzGreen3_eq_regGreen (k : ℝ) (x : E3) : helmholtzGreen3 k x = regGreen k 0 x := by
  simp [helmholtzGreen3, regGreen, regH, regS, Real.sqrt_sq (norm_nonneg x)]

theorem regS_sq (ε t : ℝ) (ht : -ε ^ 2 < t) : regS ε t ^ 2 = (t : ℂ) + (ε : ℂ) ^ 2 := by
  unfold regS
  have hpos : 0 ≤ t + ε ^ 2 := by linarith
  rw [← Complex.ofReal_pow, Real.sq_sqrt hpos]
  push_cast; ring

theorem regGreen_helmholtz (k ε : ℝ) (x : E3) (hx : -ε ^ 2 < ‖x‖ ^ 2) :
    coordLaplacian3 (regGreen k ε) x + (k : ℂ) ^ 2 * regGreen k ε x = regK k ε x := by
  have h := coordLaplacian3_radial (regH k ε) (regH1 k ε) (regH2 k ε) (-ε ^ 2)
    (fun t ht => regH_hasDerivAt k ε t ht) (fun t ht => regH1_hasDerivAt k ε t ht) x hx
  have hfun : regGreen k ε = fun y => regH k ε (‖y‖ ^ 2) := rfl
  rw [hfun, h]
  have hne := regS_ne_zero ε _ hx
  have hsq := regS_sq ε _ hx
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hρ : ((‖x‖ ^ 2 : ℝ) : ℂ) = regS ε (‖x‖ ^ 2) ^ 2 - (ε : ℂ) ^ 2 := by
    rw [hsq]; ring
  unfold regK regH regH1 regH2
  rw [hρ]
  field_simp
  push_cast
  ring


theorem integrable_mul_of_compactSupport {g χ : E3 → ℂ} (hg : Continuous g) (hχ : Continuous χ)
    (hχs : HasCompactSupport χ) : Integrable (fun x => g x * χ x) :=
  (hg.mul hχ).integrable_of_hasCompactSupport hχs.mul_left

theorem integrable_mul_of_compactSupport' {g χ : E3 → ℂ} (hg : Continuous g) (hχ : Continuous χ)
    (hχs : HasCompactSupport χ) : Integrable (fun x => χ x * g x) :=
  (hχ.mul hg).integrable_of_hasCompactSupport hχs.mul_right

/-- Facts about the derivatives of a `C²` compactly supported test function. -/
theorem testFunction_deriv_facts (φ : E3 → ℂ) (hSmooth : ContDiff ℝ 2 φ)
    (hSupport : HasCompactSupport φ) (v : E3) :
    Continuous (fun y => fderiv ℝ φ y v) ∧ Differentiable ℝ (fun y => fderiv ℝ φ y v) ∧
      HasCompactSupport (fun y => fderiv ℝ φ y v) ∧
      Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ φ y v) x v) ∧
      HasCompactSupport (fun x => fderiv ℝ (fun y => fderiv ℝ φ y v) x v) := by
  have h1 : ContDiff ℝ 1 (fun y => fderiv ℝ φ y v) :=
    (hSmooth.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hs1 : HasCompactSupport (fun y => fderiv ℝ φ y v) := hSupport.fderiv_apply (𝕜 := ℝ) v
  refine ⟨h1.continuous, h1.differentiable (by norm_num), hs1, ?_, hs1.fderiv_apply (𝕜 := ℝ) v⟩
  exact (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Two integrations by parts along one direction. -/
theorem integral_mul_second_deriv_symm (f φ : E3 → ℂ) (v : E3)
    (hf : Differentiable ℝ f) (hf1 : Differentiable ℝ (fun y => fderiv ℝ f y v))
    (hfc : Continuous f) (hf1c : Continuous (fun y => fderiv ℝ f y v))
    (hf2c : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v))
    (hSmooth : ContDiff ℝ 2 φ) (hSupport : HasCompactSupport φ) :
    ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ φ y v) x v =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ f y v) x v * φ x := by
  obtain ⟨hgc, hgd, hgs, hg2c, hg2s⟩ := testFunction_deriv_facts φ hSmooth hSupport v
  have hφc : Continuous φ := hSmooth.continuous
  have hφd : Differentiable ℝ φ := hSmooth.differentiable (by norm_num)
  have step1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := f) (g := fun y => fderiv ℝ φ y v) (v := v)
    (integrable_mul_of_compactSupport hf1c hgc hgs)
    (integrable_mul_of_compactSupport hfc hg2c hg2s)
    (integrable_mul_of_compactSupport hfc hgc hgs)
    (fun x _ => hf x) (fun x _ => hgd x)
  have step2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y => fderiv ℝ f y v) (g := φ) (v := v)
    (integrable_mul_of_compactSupport hf2c hφc hSupport)
    (integrable_mul_of_compactSupport hf1c hgc hgs)
    (integrable_mul_of_compactSupport hf1c hφc hSupport)
    (fun x _ => hf1 x) (fun x _ => hφd x)
  rw [step1, step2, neg_neg]


theorem continuous_regS (ε : ℝ) : Continuous (fun x : E3 => regS ε (‖x‖ ^ 2)) := by
  unfold regS; fun_prop

theorem regS_comp_ne_zero {ε : ℝ} (hε : 0 < ε) (x : E3) : regS ε (‖x‖ ^ 2) ≠ 0 :=
  regS_ne_zero ε _ (by have := sq_nonneg ‖x‖; have := pow_pos hε 2; linarith)

theorem pi_mul_ne_zero' (c : ℂ) (hc : c ≠ 0) : c * (π : ℂ) ≠ 0 :=
  mul_ne_zero hc (by exact_mod_cast Real.pi_ne_zero)

theorem continuous_regH {k ε : ℝ} (hε : 0 < ε) : Continuous (fun x : E3 => regH k ε (‖x‖ ^ 2)) := by
  have hc := continuous_regS (ε := ε)
  have hnum : Continuous (fun x : E3 => Complex.exp (Complex.I * k * regS ε (‖x‖ ^ 2))) :=
    (continuous_const.mul hc).cexp
  have hden : Continuous (fun x : E3 => 4 * (π : ℂ) * regS ε (‖x‖ ^ 2)) := continuous_const.mul hc
  exact hnum.div hden (fun x => mul_ne_zero (pi_mul_ne_zero' 4 (by norm_num))
    (regS_comp_ne_zero hε x))

theorem continuous_regH1 {k ε : ℝ} (hε : 0 < ε) :
    Continuous (fun x : E3 => regH1 k ε (‖x‖ ^ 2)) := by
  have hc := continuous_regS (ε := ε)
  have hnum : Continuous (fun x : E3 => Complex.exp (Complex.I * k * regS ε (‖x‖ ^ 2)) *
      (Complex.I * k * regS ε (‖x‖ ^ 2) - 1)) :=
    (continuous_const.mul hc).cexp.mul ((continuous_const.mul hc).sub continuous_const)
  have hden : Continuous (fun x : E3 => 8 * (π : ℂ) * regS ε (‖x‖ ^ 2) ^ 3) :=
    continuous_const.mul (hc.pow 3)
  exact hnum.div hden (fun x => mul_ne_zero (pi_mul_ne_zero' 8 (by norm_num))
    (pow_ne_zero _ (regS_comp_ne_zero hε x)))

theorem continuous_regH2 {k ε : ℝ} (hε : 0 < ε) :
    Continuous (fun x : E3 => regH2 k ε (‖x‖ ^ 2)) := by
  have hc := continuous_regS (ε := ε)
  have hnum : Continuous (fun x : E3 => Complex.exp (Complex.I * k * regS ε (‖x‖ ^ 2)) *
      (3 - 3 * Complex.I * k * regS ε (‖x‖ ^ 2) - k ^ 2 * regS ε (‖x‖ ^ 2) ^ 2)) :=
    (continuous_const.mul hc).cexp.mul
      ((continuous_const.sub (continuous_const.mul hc)).sub (continuous_const.mul (hc.pow 2)))
  have hden : Continuous (fun x : E3 => 16 * (π : ℂ) * regS ε (‖x‖ ^ 2) ^ 5) :=
    continuous_const.mul (hc.pow 5)
  exact hnum.div hden (fun x => mul_ne_zero (pi_mul_ne_zero' 16 (by norm_num))
    (pow_ne_zero _ (regS_comp_ne_zero hε x)))

theorem continuous_regK {k ε : ℝ} (hε : 0 < ε) : Continuous (regK k ε) := by
  have hc := continuous_regS (ε := ε)
  have hnum : Continuous (fun x : E3 => -((ε ^ 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * k * regS ε (‖x‖ ^ 2)) *
      (3 - 3 * Complex.I * k * regS ε (‖x‖ ^ 2) - k ^ 2 * regS ε (‖x‖ ^ 2) ^ 2)) :=
    (continuous_const.mul (continuous_const.mul hc).cexp).mul
      ((continuous_const.sub (continuous_const.mul hc)).sub (continuous_const.mul (hc.pow 2)))
  have hden : Continuous (fun x : E3 => 4 * (π : ℂ) * regS ε (‖x‖ ^ 2) ^ 5) :=
    continuous_const.mul (hc.pow 5)
  exact hnum.div hden (fun x => mul_ne_zero (pi_mul_ne_zero' 4 (by norm_num))
    (pow_ne_zero _ (regS_comp_ne_zero hε x)))

theorem neg_sq_lt_norm_sq {ε : ℝ} (hε : 0 < ε) (x : E3) : -ε ^ 2 < ‖x‖ ^ 2 := by
  have := sq_nonneg ‖x‖; have := pow_pos hε 2; linarith

theorem regGreen_deriv_facts {k ε : ℝ} (hε : 0 < ε) (v : E3) :
    Differentiable ℝ (regGreen k ε) ∧ Differentiable ℝ (fun y => fderiv ℝ (regGreen k ε) y v) ∧
      Continuous (regGreen k ε) ∧ Continuous (fun y => fderiv ℝ (regGreen k ε) y v) ∧
      Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ (regGreen k ε) y v) x v) := by
  have hpos := neg_sq_lt_norm_sq hε
  have hD : ∀ x : E3, HasFDerivAt (regGreen k ε) _ x := fun x =>
    radial_hasFDerivAt (regH k ε) (regH1 k ε) x (regH_hasDerivAt k ε _ (hpos x))
  have hD1 : ∀ x : E3, HasFDerivAt (fun y : E3 => regH1 k ε (‖y‖ ^ 2)) _ x := fun x =>
    radial_hasFDerivAt (regH1 k ε) (regH2 k ε) x (regH1_hasDerivAt k ε _ (hpos x))
  have hF1 : (fun y => fderiv ℝ (regGreen k ε) y v) =
      fun y : E3 => ((2 * ⟪y, v⟫ : ℝ) : ℂ) * regH1 k ε (‖y‖ ^ 2) := by
    funext y
    exact radial_fderiv_apply (regH k ε) (regH1 k ε) y v (regH_hasDerivAt k ε _ (hpos y))
  have hF2 : (fun x => fderiv ℝ (fun y => fderiv ℝ (regGreen k ε) y v) x v) =
      fun x : E3 => ((4 * ⟪x, v⟫ ^ 2 : ℝ) : ℂ) * regH2 k ε (‖x‖ ^ 2) +
        ((2 * ‖v‖ ^ 2 : ℝ) : ℂ) * regH1 k ε (‖x‖ ^ 2) := by
    funext x
    exact radial_second_apply (regH k ε) (regH1 k ε) (regH2 k ε) (-ε ^ 2)
      (fun t ht => regH_hasDerivAt k ε t ht) (fun t ht => regH1_hasDerivAt k ε t ht) x v (hpos x)
  have hc1 := continuous_regH1 (k := k) hε
  have hc2 := continuous_regH2 (k := k) hε
  refine ⟨fun x => (hD x).differentiableAt, ?_, continuous_regH hε, ?_, ?_⟩
  · rw [hF1]
    intro x
    have hlin : DifferentiableAt ℝ (fun y : E3 => ((2 * ⟪y, v⟫ : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.differentiableAt.comp x
        (((differentiableAt_id).inner ℝ (differentiableAt_const v)).const_mul 2)
    exact hlin.mul (hD1 x).differentiableAt
  · rw [hF1]
    exact (Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_id.inner continuous_const))).mul hc1
  · rw [hF2]
    exact ((Complex.continuous_ofReal.comp (continuous_const.mul
      ((continuous_id.inner continuous_const).pow 2))).mul hc2).add (continuous_const.mul hc1)

/-- Moving the Helmholtz operator from the test function onto the regularized kernel. -/
theorem regGreen_pairing {k ε : ℝ} (hε : 0 < ε) (φ : E3 → ℂ) (hSmooth : ContDiff ℝ 2 φ)
    (hSupport : HasCompactSupport φ) :
    ∫ x, regGreen k ε x * (coordLaplacian3 φ x + (k : ℂ) ^ 2 * φ x) =
      ∫ x, regK k ε x * φ x := by
  set e : Fin 3 → E3 := fun i => EuclideanSpace.single i (1 : ℝ) with he
  set f := regGreen k ε with hf
  have hφc : Continuous φ := hSmooth.continuous
  have hfc : Continuous f := (regGreen_deriv_facts (k := k) hε 0).2.2.1
  have hInt1 : ∀ i, Integrable (fun x => f x * fderiv ℝ (fun y => fderiv ℝ φ y (e i)) x (e i)) :=
    fun i => by
      obtain ⟨-, -, -, h4, h5⟩ := testFunction_deriv_facts φ hSmooth hSupport (e i)
      exact integrable_mul_of_compactSupport hfc h4 h5
  have hInt2 : ∀ i, Integrable (fun x => fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i) * φ x) :=
    fun i => by
      obtain ⟨-, -, -, -, h5⟩ := regGreen_deriv_facts (k := k) hε (e i)
      exact integrable_mul_of_compactSupport h5 hφc hSupport
  have hInt3 : Integrable (fun x => f x * φ x) := integrable_mul_of_compactSupport hfc hφc hSupport
  have hL : (fun x => f x * (coordLaplacian3 φ x + (k : ℂ) ^ 2 * φ x)) =
      fun x => f x * fderiv ℝ (fun y => fderiv ℝ φ y (e 0)) x (e 0) +
        f x * fderiv ℝ (fun y => fderiv ℝ φ y (e 1)) x (e 1) +
        f x * fderiv ℝ (fun y => fderiv ℝ φ y (e 2)) x (e 2) + (k : ℂ) ^ 2 * (f x * φ x) := by
    funext x; simp only [coordLaplacian3, he, Fin.sum_univ_three]; ring
  have hR : (fun x => regK k ε x * φ x) =
      fun x => fderiv ℝ (fun y => fderiv ℝ f y (e 0)) x (e 0) * φ x +
        fderiv ℝ (fun y => fderiv ℝ f y (e 1)) x (e 1) * φ x +
        fderiv ℝ (fun y => fderiv ℝ f y (e 2)) x (e 2) * φ x + (k : ℂ) ^ 2 * (f x * φ x) := by
    funext x
    rw [← regGreen_helmholtz k ε x (neg_sq_lt_norm_sq hε x)]
    simp only [coordLaplacian3, he, hf, Fin.sum_univ_three]; ring
  have hSym : ∀ i, ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ φ y (e i)) x (e i) =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ f y (e i)) x (e i) * φ x := fun i => by
    obtain ⟨d1, d2, c0, c1, c2⟩ := regGreen_deriv_facts (k := k) hε (e i)
    exact integral_mul_second_deriv_symm f φ (e i) d1 d2 c0 c1 c2 hSmooth hSupport
  have hA : ∀ (a b c d : E3 → ℂ), Integrable a → Integrable b → Integrable c → Integrable d →
      ∫ x, a x + b x + c x + d x = (∫ x, a x) + (∫ x, b x) + (∫ x, c x) + ∫ x, d x := by
    intro a b c d ha hb hc hd
    rw [integral_add (f := fun x => a x + b x + c x) ((ha.add hb).add hc) hd,
      integral_add (f := fun x => a x + b x) (ha.add hb) hc, integral_add ha hb]
  rw [hL, hR, hA _ _ _ _ (hInt1 0) (hInt1 1) (hInt1 2) (hInt3.const_mul _),
    hA _ _ _ _ (hInt2 0) (hInt2 1) (hInt2 2) (hInt3.const_mul _), hSym 0, hSym 1, hSym 2]

theorem radial_profile_tendsto :
    Tendsto (fun r : ℝ => r ^ 3 / (3 * √(r ^ 2 + 1) ^ 3)) atTop (𝓝 (1 / 3)) := by
  have hinv : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num))
  have hcont : ContinuousAt (fun t : ℝ => 1 / (3 * √(1 + t) ^ 3)) 0 := by
    refine continuousAt_const.div (continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).sqrt.pow 3)) ?_
    show (3:ℝ) * √(1 + 0) ^ 3 ≠ 0
    rw [add_zero, Real.sqrt_one]; norm_num
  have h := hcont.tendsto.comp hinv
  simp only [add_zero, Real.sqrt_one, one_pow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp]
  have hs : √(r ^ 2 + 1) = r * √(1 + (r ^ 2)⁻¹) := by
    rw [← Real.sqrt_sq hr.le, ← Real.sqrt_mul (sq_nonneg r)]
    congr 1
    field_simp
    exact Real.sq_sqrt (sq_nonneg _)
  rw [hs]
  have hpos : 0 < √(1 + (r ^ 2)⁻¹) := Real.sqrt_pos.2 (by positivity)
  field_simp

theorem radial_profile_integral :
    ∫ r in Ioi (0 : ℝ), r ^ 2 * (√(r ^ 2 + 1) ^ 5)⁻¹ = 1 / 3 := by
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r ^ 3 / (3 * √(r ^ 2 + 1) ^ 3))
      (r ^ 2 * (√(r ^ 2 + 1) ^ 5)⁻¹) r := by
    intro r
    have hpos : 0 < r ^ 2 + 1 := by positivity
    have hsq : HasDerivAt (fun r : ℝ => √(r ^ 2 + 1)) (2 * r / (2 * √(r ^ 2 + 1))) r := by
      have := ((hasDerivAt_pow 2 r).add_const 1).sqrt hpos.ne'
      simpa using this
    have hs0 : 0 < √(r ^ 2 + 1) := Real.sqrt_pos.2 hpos
    have h := (hasDerivAt_pow 3 r).div ((hsq.pow 3).const_mul 3)
      (by simp only [Pi.pow_apply]; positivity)
    convert h using 1
    have hss : √(r ^ 2 + 1) ^ 2 = r ^ 2 + 1 := Real.sq_sqrt hpos.le
    simp only [Pi.pow_apply]
    set s := √(r ^ 2 + 1)
    field_simp
    norm_num
    linear_combination (-3 * r ^ 2 * s ^ 2) * hss
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' (a := 0) (fun r _ => hderiv r)
    (fun r _ => by positivity) radial_profile_tendsto
  rw [h]
  simp


theorem japanese_five_eq (y : E3) :
    (√(‖y‖ ^ 2 + 1) ^ 5)⁻¹ = ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(5 : ℝ) / 2) := by
  have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
  rw [Real.sqrt_eq_rpow, add_comm (‖y‖ ^ 2), ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    ← Real.rpow_neg hpos.le]
  norm_num

theorem integrable_japanese_five :
    Integrable (fun y : E3 => (√(‖y‖ ^ 2 + 1) ^ 5)⁻¹) := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := E3) (μ := volume) (r := 5)
    (by simp; norm_num)
  simpa only [japanese_five_eq] using h

theorem integral_japanese_five :
    ∫ y : E3, (√(‖y‖ ^ 2 + 1) ^ 5)⁻¹ = 4 * π / 3 := by
  have h := integral_fun_norm_addHaar (volume : Measure E3)
    (fun r : ℝ => (√(r ^ 2 + 1) ^ 5)⁻¹)
  rw [h]
  have hball : (volume : Measure E3).real (Metric.ball 0 1) = π * 4 / 3 := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_three]
    positivity
  simp only [finrank_euclideanSpace_fin, hball, smul_eq_mul]
  norm_num only [nsmul_eq_mul]
  rw [radial_profile_integral]
  ring


/-- Japanese bracket `√(‖y‖² + 1)`. -/
noncomputable def jb (y : E3) : ℝ := √(‖y‖ ^ 2 + 1)

theorem jb_pos (y : E3) : 0 < jb y := Real.sqrt_pos.2 (by positivity)

theorem continuous_jb : Continuous jb := by unfold jb; fun_prop

theorem regS_smul {ε : ℝ} (hε : 0 < ε) (y : E3) :
    regS ε (‖ε • y‖ ^ 2) = ((ε * jb y : ℝ) : ℂ) := by
  unfold regS jb
  congr 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
    show (ε * ‖y‖) ^ 2 + ε ^ 2 = ε ^ 2 * (‖y‖ ^ 2 + 1) by ring,
    Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]

/-- The rescaled regularized kernel. -/
noncomputable def scaledK (k ε : ℝ) (y : E3) : ℂ :=
  -Complex.exp (Complex.I * k * ((ε * jb y : ℝ) : ℂ)) *
    (3 - 3 * Complex.I * k * ((ε * jb y : ℝ) : ℂ) - k ^ 2 * ((ε * jb y : ℝ) : ℂ) ^ 2) /
      (4 * π * (jb y : ℂ) ^ 5)

theorem regK_smul {k ε : ℝ} (hε : 0 < ε) (y : E3) :
    (ε : ℂ) ^ 3 * regK k ε (ε • y) = scaledK k ε y := by
  unfold regK scaledK
  rw [regS_smul hε y]
  have hjb : (jb y : ℂ) ≠ 0 := by exact_mod_cast (jb_pos y).ne'
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem integral_regK_eq {k ε : ℝ} (hε : 0 < ε) (φ : E3 → ℂ) :
    ∫ x, regK k ε x * φ x = ∫ y, scaledK k ε y * φ (ε • y) := by
  have h := Measure.integral_comp_smul (volume : Measure E3) (fun x => regK k ε x * φ x) ε
  simp only [finrank_euclideanSpace_fin] at h
  have hfun : (fun y : E3 => scaledK k ε y * φ (ε • y)) =
      fun y => (ε : ℂ) ^ 3 * (regK k ε (ε • y) * φ (ε • y)) := by
    funext y; rw [← regK_smul hε y]; ring
  rw [hfun, integral_const_mul, h, abs_of_pos (by positivity), Complex.real_smul]
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  push_cast
  field_simp


theorem norm_scaledK_le (k ε : ℝ) (y : E3) (A : ℝ) (ha0 : 0 ≤ ε * jb y) (haA : ε * jb y ≤ A) :
    ‖scaledK k ε y‖ ≤ (3 + 3 * |k| * A + k ^ 2 * A ^ 2) / (4 * π) * (jb y ^ 5)⁻¹ := by
  set a := ε * jb y with ha
  have hexp : ‖Complex.exp (Complex.I * k * (a : ℂ))‖ = 1 := by
    rw [show Complex.I * k * (a : ℂ) = ((k * a : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hden : ‖(4 * π * (jb y : ℂ) ^ 5)‖ = 4 * π * jb y ^ 5 := by
    rw [show (4 * π * (jb y : ℂ) ^ 5) = ((4 * π * jb y ^ 5 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by have := jb_pos y; positivity)]
  have hP : ‖(3 - 3 * Complex.I * k * (a : ℂ) - k ^ 2 * (a : ℂ) ^ 2)‖ ≤
      3 + 3 * |k| * A + k ^ 2 * A ^ 2 := by
    calc ‖(3 - 3 * Complex.I * k * (a : ℂ) - k ^ 2 * (a : ℂ) ^ 2)‖
        ≤ ‖(3 - 3 * Complex.I * k * (a : ℂ))‖ + ‖(k : ℂ) ^ 2 * (a : ℂ) ^ 2‖ := norm_sub_le _ _
      _ ≤ ‖(3 : ℂ)‖ + ‖3 * Complex.I * k * (a : ℂ)‖ + ‖(k : ℂ) ^ 2 * (a : ℂ) ^ 2‖ := by
          gcongr; exact norm_sub_le _ _
      _ = 3 + 3 * |k| * a + k ^ 2 * a ^ 2 := by
          simp [Complex.norm_real, abs_of_nonneg ha0, sq_abs]
      _ ≤ 3 + 3 * |k| * A + k ^ 2 * A ^ 2 := by gcongr
  have hjb := jb_pos y
  rw [scaledK, norm_div, norm_mul, norm_neg, hexp, one_mul, hden]
  calc ‖(3 - 3 * Complex.I * k * (a : ℂ) - k ^ 2 * (a : ℂ) ^ 2)‖ / (4 * π * jb y ^ 5)
      ≤ (3 + 3 * |k| * A + k ^ 2 * A ^ 2) / (4 * π * jb y ^ 5) := by
        gcongr
    _ = (3 + 3 * |k| * A + k ^ 2 * A ^ 2) / (4 * π) * (jb y ^ 5)⁻¹ := by
        field_simp

theorem continuous_scaledK_joint (k : ℝ) :
    Continuous (fun p : ℝ × E3 => scaledK k p.1 p.2) := by
  have hj : Continuous (fun p : ℝ × E3 => jb p.2) := continuous_jb.comp continuous_snd
  have ha : Continuous (fun p : ℝ × E3 => (((p.1 * jb p.2 : ℝ)) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_fst.mul hj)
  have hnum : Continuous (fun p : ℝ × E3 => -Complex.exp (Complex.I * k * ((p.1 * jb p.2 : ℝ) : ℂ)) *
      (3 - 3 * Complex.I * k * ((p.1 * jb p.2 : ℝ) : ℂ) - k ^ 2 * ((p.1 * jb p.2 : ℝ) : ℂ) ^ 2)) :=
    ((continuous_const.mul ha).cexp.neg).mul
      ((continuous_const.sub (continuous_const.mul ha)).sub (continuous_const.mul (ha.pow 2)))
  have hden : Continuous (fun p : ℝ × E3 => 4 * (π : ℂ) * (jb p.2 : ℂ) ^ 5) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp hj).pow 5)
  exact hnum.div hden (fun p => mul_ne_zero (pi_mul_ne_zero' 4 (by norm_num))
    (pow_ne_zero _ (by exact_mod_cast (jb_pos p.2).ne')))

theorem integral_scaledK_zero (k : ℝ) (c : ℂ) :
    ∫ y, scaledK k 0 y * c = -c := by
  have hfun : ∀ y, scaledK k 0 y * c = (((jb y ^ 5)⁻¹ : ℝ) : ℂ) * (-3 / (4 * π) * c) := by
    intro y
    have hjb : (jb y : ℂ) ≠ 0 := by exact_mod_cast (jb_pos y).ne'
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [scaledK, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    push_cast
    field_simp
    ring
  simp_rw [hfun]
  rw [integral_mul_const, integral_complex_ofReal]
  have h := integral_japanese_five
  simp only [jb]
  rw [h]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

theorem tendsto_integral_scaledK (k : ℝ) (φ : E3 → ℂ) (hφc : Continuous φ)
    (hSupport : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ y, scaledK k ε y * φ (ε • y)) (𝓝[>] 0) (𝓝 (-φ 0)) := by
  obtain ⟨M, hM⟩ := hφc.bounded_above_of_compact_support hSupport
  obtain ⟨R, hR⟩ : ∃ R, ∀ x, φ x ≠ 0 → ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hSupport.isCompact.isBounded.subset_closedBall 0
    exact ⟨R, fun x hx => by simpa using hR (subset_tsupport φ hx)⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set A := R ^ 2 + 2 with hAdef
  set C := (3 + 3 * |k| * A + k ^ 2 * A ^ 2) / (4 * π) * M with hCdef
  have hC0 : 0 ≤ (3 + 3 * |k| * A + k ^ 2 * A ^ 2) / (4 * π) := by
    have : 0 ≤ A := by positivity
    positivity
  have hlimit : ∫ y, scaledK k 0 y * φ ((0 : ℝ) • y) = -φ 0 := by
    simp only [zero_smul]
    exact integral_scaledK_zero k (φ 0)
  rw [← hlimit]
  have hjoint : Continuous (fun p : ℝ × E3 => scaledK k p.1 p.2 * φ (p.1 • p.2)) :=
    (continuous_scaledK_joint k).mul (hφc.comp (continuous_fst.smul continuous_snd))
  refine tendsto_integral_filter_of_dominated_convergence (fun y => C * (jb y ^ 5)⁻¹) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => ?_
    exact (hjoint.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    refine ae_of_all _ fun y => ?_
    rw [norm_mul]
    by_cases hφ : φ (ε • y) = 0
    · rw [hφ, norm_zero, mul_zero]
      have := jb_pos y
      exact mul_nonneg (by rw [hCdef]; exact mul_nonneg hC0 hM0) (by positivity)
    · have hRy := hR _ hφ
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε.1] at hRy
      have hjb := jb_pos y
      have ha0 : 0 ≤ ε * jb y := mul_nonneg hε.1.le hjb.le
      have hsq : (ε * jb y) ^ 2 ≤ R ^ 2 + 1 := by
        have hj2 : jb y ^ 2 = ‖y‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
        have hεy : 0 ≤ ε * ‖y‖ := by have := hε.1; positivity
        have h1 : (ε * ‖y‖) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hεy hRy 2
        have h2 : ε ^ 2 ≤ 1 := by nlinarith [hε.1, hε.2]
        calc (ε * jb y) ^ 2 = (ε * ‖y‖) ^ 2 + ε ^ 2 := by rw [mul_pow, hj2]; ring
          _ ≤ R ^ 2 + 1 := add_le_add h1 h2
      have haA : ε * jb y ≤ A := by nlinarith [sq_nonneg (ε * jb y - 1)]
      calc ‖scaledK k ε y‖ * ‖φ (ε • y)‖
          ≤ ((3 + 3 * |k| * A + k ^ 2 * A ^ 2) / (4 * π) * (jb y ^ 5)⁻¹) * M :=
            mul_le_mul (norm_scaledK_le k ε y A ha0 haA) (hM _) (norm_nonneg _) (by positivity)
        _ = C * (jb y ^ 5)⁻¹ := by rw [hCdef]; ring
  · exact integrable_japanese_five.const_mul C
  · refine ae_of_all _ fun y => ?_
    have hpair : Continuous (fun ε : ℝ => ((ε, y) : ℝ × E3)) :=
      continuous_id.prodMk continuous_const
    have hc := (hjoint.comp hpair).tendsto 0
    simp only [Function.comp_def] at hc
    exact hc.mono_left nhdsWithin_le_nhds


theorem integrableOn_norm_inv_ball (r : ℝ) :
    IntegrableOn (fun x : E3 => ‖x‖⁻¹) (Metric.ball 0 r) := by
  have h := (integrableOn_fun_norm_addHaar (volume : Measure E3) (f := fun y : ℝ => y⁻¹)
    (r := r)).2 ?_
  · simpa using h
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  refine (integrableOn_congr_fun (f := fun y : ℝ => y) (fun y hy => ?_) measurableSet_Ioo).1
    ((continuous_id.integrableOn_Icc (a := 0) (b := r)).mono_set Ioo_subset_Icc_self)
  have : y ≠ 0 := hy.1.ne'
  field_simp

/-- `‖x‖⁻¹ ‖ψ x‖` is integrable for continuous compactly supported `ψ`. -/
theorem integrable_norm_inv_mul (ψ : E3 → ℂ) (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Integrable (fun x : E3 => ‖x‖⁻¹ * ‖ψ x‖) := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ x, ψ x ≠ 0 → ‖x‖ ≤ R := by
    obtain ⟨R, hR⟩ := hψs.isCompact.isBounded.subset_closedBall 0
    exact ⟨R, fun x hx => by simpa using hR (subset_tsupport ψ hx)⟩
  have hOn : IntegrableOn (fun x : E3 => ‖x‖⁻¹ * ‖ψ x‖) (Metric.ball 0 (R + 1)) :=
    (integrableOn_norm_inv_ball (R + 1)).mul_continuousOn_of_subset hψc.norm.continuousOn
      Metric.isOpen_ball.measurableSet (isCompact_closedBall 0 (R + 1)) Metric.ball_subset_closedBall
  refine hOn.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  have hψ : ψ x = 0 := by
    by_contra hne
    have := hR x hne
    exact hx (by simp; linarith)
  simp [hψ]

theorem norm_regH_le {k ε : ℝ} (x : E3) (hx : x ≠ 0) :
    ‖regH k ε (‖x‖ ^ 2)‖ ≤ (4 * π)⁻¹ * ‖x‖⁻¹ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  set s := √(‖x‖ ^ 2 + ε ^ 2) with hs
  have hsx : ‖x‖ ≤ s := by
    have h := Real.abs_le_sqrt (x := ‖x‖) (y := ‖x‖ ^ 2 + ε ^ 2) (by nlinarith [sq_nonneg ε])
    rwa [abs_of_nonneg (norm_nonneg x)] at h
  have hspos : 0 < s := hxpos.trans_le hsx
  have hexp : ‖Complex.exp (Complex.I * k * (s : ℂ))‖ = 1 := by
    rw [show Complex.I * k * (s : ℂ) = ((k * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hden : ‖(4 * π * (s : ℂ))‖ = 4 * π * s := by
    rw [show (4 * π * (s : ℂ)) = ((4 * π * s : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold regH regS
  rw [← hs, norm_div, hexp, hden, one_div, mul_inv]
  gcongr

theorem tendsto_integral_regGreen (k : ℝ) (ψ : E3 → ℂ) (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ => ∫ x, regGreen k ε x * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, helmholtzGreen3 k x * ψ x)) := by
  have hae : ∀ᵐ x : E3, x ≠ 0 := by
    have : (volume : Measure E3) {0} = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.2 this] with x hx
    simpa using hx
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (4 * π)⁻¹ * (‖x‖⁻¹ * ‖ψ x‖)) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((continuous_regH (k := k) (Set.mem_Ioi.1 hε)).mul hψc).aestronglyMeasurable
  · refine Eventually.of_forall fun ε => ?_
    filter_upwards [hae] with x hx
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_regH_le x hx) (norm_nonneg _)
  · exact (integrable_norm_inv_mul ψ hψc hψs).const_mul _
  · filter_upwards [hae] with x hx
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [helmholtzGreen3_eq_regGreen]
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Tendsto.mul_const _ ?_
    have hsc : Continuous (fun ε : ℝ => regS ε (‖x‖ ^ 2)) := by unfold regS; fun_prop
    have hnum : Continuous (fun ε : ℝ => Complex.exp (Complex.I * k * regS ε (‖x‖ ^ 2))) :=
      (continuous_const.mul hsc).cexp
    have hden : Continuous (fun ε : ℝ => 4 * (π : ℂ) * regS ε (‖x‖ ^ 2)) :=
      continuous_const.mul hsc
    have h0 : 4 * (π : ℂ) * regS 0 (‖x‖ ^ 2) ≠ 0 :=
      mul_ne_zero (pi_mul_ne_zero' 4 (by norm_num))
        (regS_ne_zero 0 _ (by have := pow_pos hxpos 2; linarith))
    exact (hnum.continuousAt.div hden.continuousAt h0).tendsto


/-- The Helmholtz operator applied to a `C²` compactly supported test function is continuous and
compactly supported. -/
theorem helmholtz_testFunction_facts (k : ℝ) (φ : E3 → ℂ) (hSmooth : ContDiff ℝ 2 φ)
    (hSupport : HasCompactSupport φ) :
    Continuous (fun x => coordLaplacian3 φ x + (k : ℂ) ^ 2 * φ x) ∧
      HasCompactSupport (fun x => coordLaplacian3 φ x + (k : ℂ) ^ 2 * φ x) := by
  obtain ⟨-, -, -, c0, s0⟩ := testFunction_deriv_facts φ hSmooth hSupport
    (EuclideanSpace.single 0 (1 : ℝ))
  obtain ⟨-, -, -, c1, s1⟩ := testFunction_deriv_facts φ hSmooth hSupport
    (EuclideanSpace.single 1 (1 : ℝ))
  obtain ⟨-, -, -, c2, s2⟩ := testFunction_deriv_facts φ hSmooth hSupport
    (EuclideanSpace.single 2 (1 : ℝ))
  have hΔ : coordLaplacian3 φ = fun x =>
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single 0 (1 : ℝ))) x
        (EuclideanSpace.single 0 (1 : ℝ)) +
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single 1 (1 : ℝ))) x
        (EuclideanSpace.single 1 (1 : ℝ)) +
      fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single 2 (1 : ℝ))) x
        (EuclideanSpace.single 2 (1 : ℝ)) := by
    funext x; simp only [coordLaplacian3, Fin.sum_univ_three]
  rw [hΔ]
  exact ⟨((c0.add c1).add c2).add (continuous_const.mul hSmooth.continuous),
    ((s0.add s1).add s2).add (hSupport.mul_left)⟩

end HelmholtzFundamental

open HelmholtzFundamental

/-- Away from the origin, the outgoing Green function solves the Helmholtz equation. -/
theorem helmholtzGreen3_helmholtz (k : ℝ) (x : E3) (hx : x ≠ 0) :
    coordLaplacian3 (helmholtzGreen3 k) x + (k : ℂ) ^ 2 * helmholtzGreen3 k x = 0 := by
  have hfun : helmholtzGreen3 k = regGreen k 0 := funext (helmholtzGreen3_eq_regGreen k)
  have hpos : -(0 : ℝ) ^ 2 < ‖x‖ ^ 2 := by
    have := pow_pos (norm_pos_iff.2 hx) 2
    simpa using this
  rw [hfun, regGreen_helmholtz k 0 x hpos]
  simp [regK]

/-- The outgoing Green function is locally integrable: its product with any continuous compactly
supported function is integrable. -/
theorem integrable_helmholtzGreen3_mul (k : ℝ) (ψ : E3 → ℂ) (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) : Integrable (fun x => helmholtzGreen3 k x * ψ x) := by
  have hmeas : AEStronglyMeasurable (fun x => helmholtzGreen3 k x * ψ x) := by
    have : Measurable (helmholtzGreen3 k) := by unfold helmholtzGreen3; fun_prop
    exact (this.mul hψc.measurable).aestronglyMeasurable
  refine ((integrable_norm_inv_mul ψ hψc hψs).const_mul (4 * π)⁻¹).mono' hmeas ?_
  have hae : ∀ᵐ x : E3, x ≠ 0 := by
    have : (volume : Measure E3) {0} = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.2 this] with x hx
    simpa using hx
  filter_upwards [hae] with x hx
  rw [norm_mul, ← mul_assoc, helmholtzGreen3_eq_regGreen]
  exact mul_le_mul_of_nonneg_right (norm_regH_le x hx) (norm_nonneg _)

/-- **Fundamental solution of the three-dimensional Helmholtz operator.** For every `C²` compactly
supported test function `φ`, `∫ G (Δφ + k²φ) = -φ(0)` with `G x = e^{ik|x|}/(4π|x|)`. -/
theorem helmholtzGreen3_fundamental_solution (k : ℝ) (φ : E3 → ℂ) (hSmooth : ContDiff ℝ 2 φ)
    (hSupport : HasCompactSupport φ) :
    ∫ x, helmholtzGreen3 k x * (coordLaplacian3 φ x + (k : ℂ) ^ 2 * φ x) = -φ 0 := by
  obtain ⟨hψc, hψs⟩ := helmholtz_testFunction_facts k φ hSmooth hSupport
  have h1 := tendsto_integral_regGreen k _ hψc hψs
  have h2 := tendsto_integral_scaledK k φ hSmooth.continuous hSupport
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_regK_eq (Set.mem_Ioi.1 hε), regGreen_pairing (Set.mem_Ioi.1 hε) φ hSmooth hSupport]


/-- For a `C²` function the coordinate Laplacian agrees with Mathlib's Laplacian. -/
theorem coordLaplacian3_eq_laplacian (φ : E3 → ℂ) (hSmooth : ContDiff ℝ 2 φ) (x : E3) :
    coordLaplacian3 φ x = Laplacian.laplacian φ x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis φ
    (EuclideanSpace.basisFun (Fin 3) ℝ)]
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    ((hSmooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  unfold coordLaplacian3
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- The fundamental-solution identity with Mathlib's Laplacian `Laplacian.laplacian`. -/
theorem helmholtzGreen3_fundamental_solution_laplacian (k : ℝ) (φ : E3 → ℂ)
    (hSmooth : ContDiff ℝ 2 φ) (hSupport : HasCompactSupport φ) :
    ∫ x, helmholtzGreen3 k x * (Laplacian.laplacian φ x + (k : ℂ) ^ 2 * φ x) = -φ 0 := by
  simp_rw [← coordLaplacian3_eq_laplacian φ hSmooth]
  exact helmholtzGreen3_fundamental_solution k φ hSmooth hSupport

/-- Newtonian case `k = 0`: `∫ Δφ / (4π|x|) = -φ(0)`. -/
theorem newtonKernel3_fundamental_solution (φ : E3 → ℂ) (hSmooth : ContDiff ℝ 2 φ)
    (hSupport : HasCompactSupport φ) :
    ∫ x, coordLaplacian3 φ x / (4 * π * ‖x‖) = -φ 0 := by
  have h := helmholtzGreen3_fundamental_solution 0 φ hSmooth hSupport
  simpa [helmholtzGreen3, div_eq_inv_mul, mul_comm] using h

end Coelestis.Electromagnetism
