import Mathlib

/-!
# Wigner functions of Schwartz states (QD-13)

Theory. The Wigner function of a pure state `ψ` is the phase-space quasi-distribution
`W(x,p) = (2πħ)⁻¹ ∫ conj ψ(x + y/2) ψ(x - y/2) e^{ipy/ħ} dy`. It is real, its two marginals are the
position and momentum densities, and phase-space averages of position-only and momentum-only
symbols against `W` are the quantum expectation values of the corresponding operators.

Version (one degree of freedom, Schwartz states).
* States are Schwartz functions `ψ ∈ 𝓢(ℝ, ℂ)` (not normalised; every statement is bilinear in `ψ`).
* `ħ` is a real parameter; the position marginal and the expectation statements assume `0 < ħ`.
* Mathlib's Fourier transform `𝓕 f(ξ) = ∫ e^{-2πi x ξ} f(x) dx` is used; the physical momentum
  amplitude is `ψ̃(p) = (2πħ)^{-1/2} 𝓕ψ(p / 2πħ)`.
* `p̂ = -iħ d/dx` acts on `𝓢(ℝ, ℂ)` as `momOpS ħ`; `x̂` and `V(x̂)` act by multiplication.

Results.
* `wigner_eq_fourierInv`: `W(x, ·)` is `(2πħ)⁻¹` times the inverse Fourier transform of the
  Schwartz correlation `y ↦ conj ψ(x + y/2) ψ(x - y/2)`, evaluated at `p / 2πħ`.
* `wigner_conj`, `wigner_im_eq_zero`: the Wigner function is real.
* `integrable_wigner_momentum`, `integrable_wigner_position`: `W` is integrable in `p` at fixed
  `x` (for `ħ ≠ 0`) and in `x` at fixed `p`.
* `integral_wigner_momentum`: `∫ W(x,p) dp = |ψ(x)|²`.
* `integral_wigner_position`: `∫ W(x,p) dx = (2πħ)⁻¹ |𝓕ψ(p / 2πħ)|² = |ψ̃(p)|²`.
* `integral_polynomial_position_mul_wigner`: `∫ (∫ V(x) W dp) dx = ⟨ψ, V(x̂) ψ⟩` for every
  polynomial `V`.
* `integral_conj_mul_momOpS_pow`, `integral_momentum_pow_mul_wigner`:
  `⟨ψ, p̂ᵇ ψ⟩ = ∫ pᵇ |ψ̃(p)|² dp = ∫ pᵇ (∫ W dx) dp` (Plancherel).
  With the previous item this gives `⟨ψ, Ĥ ψ⟩` term by term for `H = p²/2m + V(x)`.

Proof sketch. The correlation is a product of affine reparametrisations of `ψ` and `conj ψ`, hence
Schwartz; Fourier inversion at `y = 0` gives the position marginal. For the momentum marginal the
substitution `y = 2z`, a shear `(z, u) ↦ (z, u + z)` and Fubini (with integrability from
`integrable_prod_iff'`) factor `∫ W dx` into `conj ψ̃(p) ψ̃(p)`. Momentum moments use
`𝓕(p̂ψ)(ξ) = 2πħξ 𝓕ψ(ξ)` and Plancherel.

Not covered here: the Weyl link `⟨ψ, Ŵ(f) ψ⟩ = ∬ f W` for symbols mixing `x` and `p` and the
Moyal evolution equation `∂ₜW = {H, W}_M`, with the bracket as its odd-derivative series (both in
`WignerWeyl`); mixed states (`WignerMixed`),
joint integrability on `ℝ²` (`WignerJoint`) and `L²` states beyond the Schwartz class.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap FourierTransform ComplexConjugate LineDeriv

/-- Wigner correlation `conj ψ(x + y/2) · ψ(x - y/2)`. -/
noncomputable def wignerCorr (ψ : 𝓢(ℝ, ℂ)) (x y : ℝ) : ℂ :=
  conj (ψ (x + y / 2)) * ψ (x - y / 2)

/-- Wigner function `W(x,p) = (2πħ)⁻¹ ∫ conj ψ(x + y/2) ψ(x - y/2) e^{ipy/ħ} dy`. -/
noncomputable def wigner (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) : ℂ :=
  ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
    ∫ y : ℝ, wignerCorr ψ x y * Complex.exp (((p * y / ħ : ℝ) : ℂ) * Complex.I)

lemma wignerAffine_upper (a b : ℝ) (hb : b ≠ 0) :
    ∃ (k : ℕ) (C : ℝ), ∀ y : ℝ, ‖y‖ ≤ C * (1 + ‖a + b * y‖) ^ k := by
  refine ⟨1, (1 + |a|) / |b|, fun y => ?_⟩
  have hb' : 0 < |b| := abs_pos.mpr hb
  simp only [Real.norm_eq_abs, pow_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ hb']
  have hTri : |b * y| ≤ |a + b * y| + |a| := by
    have := abs_sub (a + b * y) a
    simpa using this
  rw [abs_mul] at hTri
  nlinarith [abs_nonneg a, abs_nonneg (a + b * y), abs_nonneg y, abs_nonneg b]

/-- `y ↦ ψ(a + b y)` as a Schwartz function. -/
noncomputable def wignerAffS (a b : ℝ) (hb : b ≠ 0) (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  compCLM ℂ (g := fun y : ℝ => a + b * y) (by fun_prop) (wignerAffine_upper a b hb) ψ

private lemma affS_apply (a b : ℝ) (hb : b ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) :
    wignerAffS a b hb ψ y = ψ (a + b * y) := rfl

noncomputable def wignerConjS (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ

private lemma conjS_apply (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) : wignerConjS ψ y = conj (ψ y) := rfl

/-- The correlation `y ↦ wignerCorr ψ x y` as a Schwartz function. -/
noncomputable def wignerCorrS (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : 𝓢(ℝ, ℂ) :=
  pairing (ContinuousLinearMap.mul ℂ ℂ) (wignerConjS (wignerAffS x (1 / 2) (by norm_num) ψ))
    (wignerAffS x (-1 / 2) (by norm_num) ψ)

theorem wignerCorrS_apply (ψ : 𝓢(ℝ, ℂ)) (x y : ℝ) : wignerCorrS ψ x y = wignerCorr ψ x y := by
  simp only [wignerCorrS, pairing_apply_apply, ContinuousLinearMap.mul_apply', conjS_apply,
    affS_apply, wignerCorr]
  congr 3 <;> ring

theorem wigner_eq_fourierInv (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ ψ x p =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * 𝓕⁻ (wignerCorrS ψ x) (p / (2 * Real.pi * ħ)) := by
  rw [wigner, fourierInv_coe, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [wignerCorrS_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 3
  field_simp

/-- **The Wigner function is real.** -/
theorem wigner_conj (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) : conj (wigner ħ ψ x p) = wigner ħ ψ x p := by
  rw [wigner, map_mul, map_inv₀, Complex.conj_ofReal, ← integral_conj]
  congr 1
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [wignerCorr, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I]
  rw [show x + -y / 2 = x - y / 2 by ring, show x - -y / 2 = x + y / 2 by ring]
  congr 1
  · ring
  · congr 1; push_cast; ring

theorem wigner_im_eq_zero (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) : (wigner ħ ψ x p).im = 0 :=
  Complex.conj_eq_iff_im.mp (wigner_conj ħ ψ x p)

/-- For fixed `x`, the Wigner function is integrable in `p`. -/
theorem integrable_wigner_momentum (ħ : ℝ) (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun p => wigner ħ ψ x p) := by
  have hc : (2 * Real.pi * ħ) ≠ 0 := by positivity
  simp_rw [wigner_eq_fourierInv ħ]
  exact ((𝓕⁻ (wignerCorrS ψ x)).integrable.comp_div hc).const_mul _

/-- **Position marginal.** `∫ W(x,p) dp = |ψ(x)|²`. -/
theorem integral_wigner_momentum (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫ p, wigner ħ ψ x p = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hc : 0 < 2 * Real.pi * ħ := by positivity
  simp_rw [wigner_eq_fourierInv ħ]
  rw [integral_const_mul, Measure.integral_comp_div (fun ξ => 𝓕⁻ (wignerCorrS ψ x) ξ),
    abs_of_pos hc]
  have hInv : ∫ ξ, 𝓕⁻ (wignerCorrS ψ x) ξ = wignerCorrS ψ x 0 := by
    have h := congrArg (fun f : 𝓢(ℝ, ℂ) => f 0) (FourierInvPair.fourier_fourierInv_eq (F := 𝓢(ℝ, ℂ)) (wignerCorrS ψ x))
    rw [← h, fourier_coe, Real.fourier_eq]
    simp
  rw [hInv, wignerCorrS_apply, wignerCorr, zero_div, add_zero, sub_zero, Complex.conj_mul',
    Complex.real_smul]
  push_cast
  field_simp

/-- The momentum operator `p̂ = -iħ d/dx` on `𝓢(ℝ, ℂ)`. -/
noncomputable def momOpS (ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-(Complex.I * ħ)) • derivCLM ℂ ℂ

/-- Phase factor `e^{ir}`. -/
private noncomputable def phase (r : ℝ) : ℂ := Complex.exp ((r : ℂ) * Complex.I)

private lemma phase_add (r s : ℝ) : phase (r + s) = phase r * phase s := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma norm_phase (r : ℝ) : ‖phase r‖ = 1 := Complex.norm_exp_ofReal_mul_I r

private lemma conj_phase (r : ℝ) : conj (phase r) = phase (-r) := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg, neg_mul, mul_neg]

private lemma continuous_phase : Continuous phase := by
  unfold phase; fun_prop

/-- Kernel `K(z,u) = conj ψ(u) ψ(u - 2z) e^{2ipz/ħ}` used for the position integral. -/
private noncomputable def posKernel (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p z u : ℝ) : ℂ :=
  conj (ψ u) * (ψ (u - 2 * z) * phase (2 * p * z / ħ))

private lemma integral_comp_two_mul (g : ℝ → ℂ) : ∫ y, g y = 2 * ∫ z, g (2 * z) := by
  rw [Measure.integral_comp_mul_left g 2]
  norm_num [Complex.real_smul]
  ring

private lemma integral_norm_sub_two_mul (ψ : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ∫ z, ‖ψ (u - 2 * z)‖ = (1 / 2 : ℝ) * ∫ v, ‖ψ v‖ := by
  rw [Measure.integral_comp_mul_left (fun w => ‖ψ (u - w)‖) 2,
    integral_sub_left_eq_self (fun v => ‖ψ v‖) volume u]
  norm_num

private lemma integrable_posKernel (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) :
    Integrable (fun q : ℝ × ℝ => posKernel ħ ψ p q.1 q.2) (volume.prod volume) := by
  have hψc := ψ.continuous
  have hCont : Continuous (fun q : ℝ × ℝ => posKernel ħ ψ p q.1 q.2) := by
    unfold posKernel
    have := continuous_phase
    fun_prop
  rw [integrable_prod_iff' hCont.aestronglyMeasurable]
  constructor
  · refine Filter.Eventually.of_forall fun u => ?_
    have hAff := (wignerAffS u (-2) (by norm_num) ψ).integrable (μ := volume)
    refine (hAff.norm.const_mul ‖ψ u‖).mono'
      (hCont.comp (Continuous.prodMk continuous_id continuous_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => le_of_eq ?_)
    simp only [posKernel, norm_mul, Complex.norm_conj, norm_phase, mul_one,
      affS_apply]
    ring_nf
  · have hEq : (fun u => ∫ z, ‖posKernel ħ ψ p z u‖) =
        fun u => ‖ψ u‖ * ((1 / 2 : ℝ) * ∫ v, ‖ψ v‖) := by
      funext u
      simp only [posKernel, norm_mul, Complex.norm_conj, norm_phase, mul_one]
      rw [integral_const_mul, integral_norm_sub_two_mul]
    rw [hEq]
    exact (ψ.integrable (μ := volume)).norm.mul_const _

private lemma momentumAmp_eq_fourier (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) :
    ∫ v, ψ v * phase (-(p * v / ħ)) = 𝓕 (ψ : ℝ → ℂ) (p / (2 * Real.pi * ħ)) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [phase, smul_eq_mul, RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  congr 3
  field_simp

private lemma integral_posKernel_z (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p u : ℝ) :
    ∫ z, posKernel ħ ψ p z u =
      conj (ψ u) * ((1 / 2 : ℂ) * phase (p * u / ħ) * ∫ v, ψ v * phase (-(p * v / ħ))) := by
  simp only [posKernel]
  rw [integral_const_mul]
  congr 1
  have hStep := Measure.integral_comp_mul_left (fun w => ψ (u - w) * phase (p * w / ħ)) 2
  have hStep2 := integral_sub_left_eq_self (fun v => ψ v * phase (p * (u - v) / ħ)) volume u
  simp only [sub_sub_cancel] at hStep2
  have hShape : (fun z => ψ (u - 2 * z) * phase (2 * p * z / ħ)) =
      fun z => ψ (u - 2 * z) * phase (p * (2 * z) / ħ) := by
    funext z; congr 2; ring
  rw [hShape, hStep, hStep2, ← integral_const_mul]
  norm_num [Complex.real_smul]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [show p * (u - v) / ħ = p * u / ħ + -(p * v / ħ) by ring, phase_add]
  ring

/-- For fixed `p`, the Wigner function is integrable in `x`. -/
theorem integrable_wigner_position (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) :
    Integrable (fun x => wigner ħ ψ x p) := by
  have hK := integrable_posKernel ħ ψ p
  have hShear := (measurePreserving_prod_add_right (volume : Measure ℝ) (volume : Measure ℝ))
  have hComp : Integrable (fun q : ℝ × ℝ => posKernel ħ ψ p q.1 (q.2 + q.1)) (volume.prod volume) :=
    (hShear.integrable_comp hK.aestronglyMeasurable).mpr hK
  have hSwap := hComp.swap
  have hInt := hSwap.integral_prod_left
  have hEq : (fun x => wigner ħ ψ x p) =
      fun x => ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * (2 * ∫ z, posKernel ħ ψ p z (x + z)) := by
    funext x
    rw [wigner, integral_comp_two_mul]
    congr 3
    funext z
    simp only [wignerCorr, posKernel, phase]
    rw [mul_assoc]
    congr 2
    · congr 2; ring
    · congr 1; ring
    · congr 2; push_cast; ring
  rw [hEq]
  exact (hInt.const_mul 2).const_mul _

/-- **Momentum marginal.** `∫ W(x,p) dx = (2πħ)⁻¹ |𝓕ψ(p / 2πħ)|²`, i.e. the momentum density
`|ψ̃(p)|²` of `ψ̃(p) = (2πħ)^{-1/2} ∫ ψ(x) e^{-ipx/ħ} dx`. -/
theorem integral_wigner_position (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) :
    ∫ x, wigner ħ ψ x p =
      (((2 * Real.pi * ħ)⁻¹ * ‖𝓕 (ψ : ℝ → ℂ) (p / (2 * Real.pi * ħ))‖ ^ 2 : ℝ) : ℂ) := by
  have hK := integrable_posKernel ħ ψ p
  have hShear := (measurePreserving_prod_add_right (volume : Measure ℝ) (volume : Measure ℝ))
  have hComp : Integrable (fun q : ℝ × ℝ => posKernel ħ ψ p q.1 (q.2 + q.1)) (volume.prod volume) :=
    (hShear.integrable_comp hK.aestronglyMeasurable).mpr hK
  have hEq : (fun x => wigner ħ ψ x p) =
      fun x => ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * (2 * ∫ z, posKernel ħ ψ p z (x + z)) := by
    funext x
    rw [wigner, integral_comp_two_mul]
    congr 3
    funext z
    simp only [wignerCorr, posKernel, phase]
    rw [mul_assoc]
    congr 2
    · congr 2; ring
    · congr 1; ring
    · congr 2; push_cast; ring
  rw [hEq, integral_const_mul, integral_const_mul]
  have hSwap1 : ∫ x, ∫ z, posKernel ħ ψ p z (x + z) = ∫ z, ∫ x, posKernel ħ ψ p z (x + z) :=
    integral_integral_swap (f := fun x z => posKernel ħ ψ p z (x + z)) hComp.swap
  have hShift : ∀ z, ∫ x, posKernel ħ ψ p z (x + z) = ∫ u, posKernel ħ ψ p z u :=
    fun z => integral_add_right_eq_self (fun u => posKernel ħ ψ p z u) z
  have hSwap2 : ∫ z, ∫ u, posKernel ħ ψ p z u = ∫ u, ∫ z, posKernel ħ ψ p z u :=
    integral_integral_swap (f := fun z u => posKernel ħ ψ p z u) hK
  rw [hSwap1, funext hShift, hSwap2, funext (integral_posKernel_z ħ ψ p)]
  set Ψ := ∫ v, ψ v * phase (-(p * v / ħ)) with hΨ
  have hConj : ∫ u, conj (ψ u) * phase (p * u / ħ) = conj Ψ := by
    rw [hΨ, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [map_mul, conj_phase, neg_neg]
  have hPull : ∫ u, conj (ψ u) * ((1 / 2 : ℂ) * phase (p * u / ħ) * Ψ) =
      ((1 / 2 : ℂ) * Ψ) * ∫ u, conj (ψ u) * phase (p * u / ħ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    ring
  rw [hPull, hConj, hΨ, momentumAmp_eq_fourier, mul_assoc (1 / 2 : ℂ), Complex.mul_conj']
  push_cast
  ring

theorem momOpS_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    momOpS ħ ψ x = -(Complex.I * ħ) * deriv (ψ : ℝ → ℂ) x := by
  simp [momOpS, derivCLM_apply]

private lemma fourier_momOpS (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (momOpS ħ ψ) ξ = ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) * 𝓕 ψ ξ := by
  have hD : derivCLM ℂ ℂ ψ = ∂_{(1 : ℝ)} ψ := by
    ext x
    rw [derivCLM_apply, lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
  have hS : momOpS ħ ψ = (-(Complex.I * ħ)) • ∂_{(1 : ℝ)} ψ := by
    rw [← hD]; rfl
  rw [hS, FourierTransform.fourier_smul, fourier_lineDerivOp_eq]
  simp
  ring_nf
  simp [Complex.I_sq]
  ring_nf
  rw [smulLeftCLM_apply_apply (by fun_prop)]
  rw [Complex.real_smul]
  ring

private lemma fourier_momOpS_pow (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) (ξ : ℝ) :
    𝓕 ((momOpS ħ ^ b) ψ) ξ = ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) ^ b * 𝓕 ψ ξ := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ']
    change 𝓕 (momOpS ħ ((momOpS ħ ^ b) ψ)) ξ = _
    rw [fourier_momOpS, ih, pow_succ']
    ring

/-- **Momentum moments.** By Plancherel, `⟨ψ, p̂ᵇ ψ⟩ = ∫ pᵇ |ψ̃(p)|² dp` with
`|ψ̃(p)|² = (2πħ)⁻¹ |𝓕ψ(p / 2πħ)|²`. -/
theorem integral_conj_mul_momOpS_pow (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) :
    ∫ x, conj (ψ x) * (momOpS ħ ^ b) ψ x =
      ∫ p : ℝ, (p : ℂ) ^ b *
        (((2 * Real.pi * ħ)⁻¹ * ‖𝓕 (ψ : ℝ → ℂ) (p / (2 * Real.pi * ħ))‖ ^ 2 : ℝ) : ℂ) := by
  have hc : 0 < 2 * Real.pi * ħ := by positivity
  have hL : ∫ x, conj (ψ x) * (momOpS ħ ^ b) ψ x =
      ∫ ξ, ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) ^ b * ((‖𝓕 ψ ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hP := integral_inner_fourier_fourier ψ ((momOpS ħ ^ b) ψ)
    simp only [RCLike.inner_apply] at hP
    simp_rw [mul_comm (starRingEnd ℂ (ψ _))]
    rw [← hP]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [fourier_momOpS_pow, mul_assoc, Complex.mul_conj']
    push_cast
    rfl
  have hR : ∫ p : ℝ, (p : ℂ) ^ b *
        (((2 * Real.pi * ħ)⁻¹ * ‖𝓕 (ψ : ℝ → ℂ) (p / (2 * Real.pi * ħ))‖ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ *
        ∫ p, (fun ξ : ℝ => ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) ^ b * ((‖𝓕 ψ ξ‖ ^ 2 : ℝ) : ℂ))
          (p / (2 * Real.pi * ħ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    rw [fourier_coe, mul_div_cancel₀ _ hc.ne']
    push_cast
    ring
  rw [hL, hR, Measure.integral_comp_div
    (fun ξ : ℝ => ((2 * Real.pi * ħ * ξ : ℝ) : ℂ) ^ b * ((‖𝓕 ψ ξ‖ ^ 2 : ℝ) : ℂ)), abs_of_pos hc, Complex.real_smul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hc.ne'), one_mul]

/-- **Momentum observables from the Wigner function.** `∫ pᵇ (∫ W(x,p) dx) dp = ⟨ψ, p̂ᵇ ψ⟩`
with `p̂ = -iħ d/dx`. -/
theorem integral_momentum_pow_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) :
    ∫ p : ℝ, (p : ℂ) ^ b * ∫ x, wigner ħ ψ x p = ∫ x, conj (ψ x) * (momOpS ħ ^ b) ψ x := by
  rw [integral_conj_mul_momOpS_pow ħ hħ ψ b]
  simp_rw [integral_wigner_position ħ ψ]

/-- **Position observables from the Wigner function.** For every polynomial `V`,
`∫ (∫ V(x) W(x,p) dp) dx = ⟨ψ, V(x̂) ψ⟩`. -/
theorem integral_polynomial_position_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ))
    (V : Polynomial ℂ) :
    ∫ x : ℝ, ∫ p, V.eval (x : ℂ) * wigner ħ ψ x p = ∫ x, conj (ψ x) * (V.eval (x : ℂ) * ψ x) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [integral_const_mul, integral_wigner_momentum ħ hħ ψ x]
  push_cast
  rw [← Complex.mul_conj']
  ring

end Coelestis.QuantumDynamics
