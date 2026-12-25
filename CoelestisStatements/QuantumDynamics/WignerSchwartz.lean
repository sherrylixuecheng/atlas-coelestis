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

noncomputable def wignerConjS (ψ : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ

/-- The correlation `y ↦ wignerCorr ψ x y` as a Schwartz function. -/
noncomputable def wignerCorrS (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : 𝓢(ℝ, ℂ) :=
  pairing (ContinuousLinearMap.mul ℂ ℂ) (wignerConjS (wignerAffS x (1 / 2) (by norm_num) ψ))
    (wignerAffS x (-1 / 2) (by norm_num) ψ)

theorem wignerCorrS_apply (ψ : 𝓢(ℝ, ℂ)) (x y : ℝ) : wignerCorrS ψ x y = wignerCorr ψ x y := by
  sorry

theorem wigner_eq_fourierInv (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ ψ x p =
      ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * 𝓕⁻ (wignerCorrS ψ x) (p / (2 * Real.pi * ħ)) := by
  sorry

/-- **The Wigner function is real.** -/
theorem wigner_conj (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) : conj (wigner ħ ψ x p) = wigner ħ ψ x p := by
  sorry

theorem wigner_im_eq_zero (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) : (wigner ħ ψ x p).im = 0 := by
  sorry

/-- For fixed `x`, the Wigner function is integrable in `p`. -/
theorem integrable_wigner_momentum (ħ : ℝ) (hħ : ħ ≠ 0) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    Integrable (fun p => wigner ħ ψ x p) := by
  sorry

/-- **Position marginal.** `∫ W(x,p) dp = |ψ(x)|²`. -/
theorem integral_wigner_momentum (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫ p, wigner ħ ψ x p = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- For fixed `p`, the Wigner function is integrable in `x`. -/
theorem integrable_wigner_position (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) :
    Integrable (fun x => wigner ħ ψ x p) := by
  sorry

/-- **Momentum marginal.** `∫ W(x,p) dx = (2πħ)⁻¹ |𝓕ψ(p / 2πħ)|²`, i.e. the momentum density
`|ψ̃(p)|²` of `ψ̃(p) = (2πħ)^{-1/2} ∫ ψ(x) e^{-ipx/ħ} dx`. -/
theorem integral_wigner_position (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (p : ℝ) :
    ∫ x, wigner ħ ψ x p =
      (((2 * Real.pi * ħ)⁻¹ * ‖𝓕 (ψ : ℝ → ℂ) (p / (2 * Real.pi * ħ))‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- The momentum operator `p̂ = -iħ d/dx` on `𝓢(ℝ, ℂ)`. -/
noncomputable def momOpS (ħ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  (-(Complex.I * ħ)) • derivCLM ℂ ℂ

theorem momOpS_apply (ħ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    momOpS ħ ψ x = -(Complex.I * ħ) * deriv (ψ : ℝ → ℂ) x := by
  sorry

/-- **Momentum moments.** By Plancherel, `⟨ψ, p̂ᵇ ψ⟩ = ∫ pᵇ |ψ̃(p)|² dp` with
`|ψ̃(p)|² = (2πħ)⁻¹ |𝓕ψ(p / 2πħ)|²`. -/
theorem integral_conj_mul_momOpS_pow (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) :
    ∫ x, conj (ψ x) * (momOpS ħ ^ b) ψ x =
      ∫ p : ℝ, (p : ℂ) ^ b *
        (((2 * Real.pi * ħ)⁻¹ * ‖𝓕 (ψ : ℝ → ℂ) (p / (2 * Real.pi * ħ))‖ ^ 2 : ℝ) : ℂ) := by
  sorry

/-- **Momentum observables from the Wigner function.** `∫ pᵇ (∫ W(x,p) dx) dp = ⟨ψ, p̂ᵇ ψ⟩`
with `p̂ = -iħ d/dx`. -/
theorem integral_momentum_pow_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ)) (b : ℕ) :
    ∫ p : ℝ, (p : ℂ) ^ b * ∫ x, wigner ħ ψ x p = ∫ x, conj (ψ x) * (momOpS ħ ^ b) ψ x := by
  sorry

/-- **Position observables from the Wigner function.** For every polynomial `V`,
`∫ (∫ V(x) W(x,p) dp) dx = ⟨ψ, V(x̂) ψ⟩`. -/
theorem integral_polynomial_position_mul_wigner (ħ : ℝ) (hħ : 0 < ħ) (ψ : 𝓢(ℝ, ℂ))
    (V : Polynomial ℂ) :
    ∫ x : ℝ, ∫ p, V.eval (x : ℂ) * wigner ħ ψ x p = ∫ x, conj (ψ x) * (V.eval (x : ℂ) * ψ x) := by
  sorry

end Coelestis.QuantumDynamics
