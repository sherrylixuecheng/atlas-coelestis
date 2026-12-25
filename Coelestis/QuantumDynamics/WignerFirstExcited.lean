import Coelestis.QuantumDynamics.WignerGaussian
import Coelestis.QuantumDynamics.WignerGaussianPath

/-!
# The Wigner function of the first excited oscillator state in closed form (QD-13)

Theory. The Wigner function of the `n`-th harmonic-oscillator eigenstate is
`W_n(x,p) = (-1)ⁿ π⁻¹ Lₙ(2(x² + p²)) e^{-x²-p²}` (`ħ = m = ω = 1`, `Lₙ` the Laguerre polynomial).
For `n = 1`, `L₁(u) = 1 - u`, so `W₁(x,p) = π⁻¹ (2(x² + p²) - 1) e^{-x²-p²}`. This module derives
that closed form from the definition of the Wigner function.

Version (one degree of freedom, `ħ = 1`). The state is `φ(x) = x e^{-x²/2}` in `𝓢(ℝ, ℂ)`, or its
normalised multiple `√2 π^{-1/4} x e^{-x²/2}`; `wigner` is the integral
`(2π)⁻¹ ∫ conj φ(x + y/2) φ(x - y/2) e^{ipy} dy`.

Results.
* `wigner_first_excited`: `W_φ(x,p) = (x² + p² - 1/2) e^{-x²-p²}/√π`.
* `wigner_first_excited_normalized`: for the normalised state,
  `W₁(x,p) = π⁻¹ (2(x² + p²) - 1) e^{-x²-p²}`, the `n = 1` Laguerre formula.

Proof sketch. The correlation is `(x² - y²/4) e^{-x²} e^{-y²/4}`. With `E(y) = e^{-y²/4 + ipy}`,
`∫ E = 2√π e^{-p²}` (Mathlib's Gaussian Fourier integral), and
`y² E = F' + (2 - 4p²) E` with `F(y) = (-2y - 4ip) E(y)`; `F` and `F'` are polynomial times
Gaussian, hence Schwartz and integrable, so `∫ F' = 0`. Therefore
`∫ (x² - y²/4) E = (x² + p² - 1/2) ∫ E`.

Not covered: the states `n ≥ 2` and the general Laguerre formula.

Catalogue id: QD-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open MeasureTheory SchwartzMap ComplexConjugate Polynomial

/-- The modulated Gaussian `E_p(y) = e^{-y²/4 + ipy}`. -/
private noncomputable def modG (p y : ℝ) : ℂ :=
  Complex.exp (-(1 / 4 : ℂ) * (y : ℂ) ^ 2 + Complex.I * p * y)

private lemma integrable_poly_modG (q : ℂ[X]) (p : ℝ) :
    Integrable (fun y : ℝ => q.eval (y : ℂ) * modG p y) := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_poly_gaussian q (1 / 4) (Complex.I * p) (by norm_num)
  have hfun : (fun y : ℝ => q.eval (y : ℂ) * modG p y) = (φ : ℝ → ℂ) :=
    funext fun y => by rw [hφ, modG]
  rw [hfun]
  exact φ.integrable

private lemma modG_hasDerivAt (p y : ℝ) :
    HasDerivAt (modG p) ((Complex.I * p - y / 2) * modG p y) y := by
  have h1 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    simpa using (hasDerivAt_pow 2 (y : ℂ)).comp_ofReal
  have h2 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := (hasDerivAt_id (y : ℂ)).comp_ofReal
  have hin := (h1.const_mul (-(1 / 4 : ℂ))).add (h2.const_mul (Complex.I * p))
  exact hin.cexp.congr_deriv (by simp only [modG, Pi.add_apply]; ring)

private lemma integral_modG (p : ℝ) :
    ∫ y : ℝ, modG p y = ((2 * Real.sqrt Real.pi * Real.exp (-(p ^ 2)) : ℝ) : ℂ) := by
  have hfun : ∀ y : ℝ, modG p y =
      Complex.exp (Complex.I * p * y) * Complex.exp (-(1 / 4 : ℂ) * (y : ℂ) ^ 2) := by
    intro y
    rw [modG, ← Complex.exp_add, add_comm]
  rw [integral_congr_ae (Filter.Eventually.of_forall hfun),
    fourierIntegral_gaussian (by norm_num) (p : ℂ)]
  have hSqrt : ((Real.pi : ℂ) / (1 / 4)) ^ (1 / 2 : ℂ) = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / (1 / 4) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hExp : Complex.exp (-(p : ℂ) ^ 2 / (4 * (1 / 4))) = ((Real.exp (-(p ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [hSqrt, hExp]
  push_cast
  ring

/-- `∫ y² E_p = (2 - 4p²) ∫ E_p`, from `∫ F' = 0` for `F = (-2y - 4ip) E_p`. -/
private lemma integral_sq_modG (p : ℝ) :
    ∫ y : ℝ, (y : ℂ) ^ 2 * modG p y = (2 - 4 * (p : ℂ) ^ 2) * ∫ y : ℝ, modG p y := by
  set F : ℝ → ℂ := fun y => (-2 * (y : ℂ) - 4 * Complex.I * p) * modG p y with hF
  have hD : ∀ y : ℝ, HasDerivAt F (((y : ℂ) ^ 2 + 4 * (p : ℂ) ^ 2 - 2) * modG p y) y := by
    intro y
    have hl : HasDerivAt (fun y : ℝ => -2 * (y : ℂ) - 4 * Complex.I * p) (-2) y := by
      simpa using (((hasDerivAt_id (y : ℂ)).comp_ofReal).const_mul (-2)).sub_const
        (4 * Complex.I * p)
    refine (hl.mul (modG_hasDerivAt p y)).congr_deriv ?_
    ring_nf
    rw [Complex.I_sq]
    ring
  have hFi : Integrable F := by
    have h := integrable_poly_modG (C (-2) * X - C (4 * Complex.I * p)) p
    simpa [hF, eval_sub, eval_mul, eval_C, eval_X, mul_assoc] using h
  have hF'i : Integrable (fun y : ℝ => ((y : ℂ) ^ 2 + 4 * (p : ℂ) ^ 2 - 2) * modG p y) := by
    have h := integrable_poly_modG (X ^ 2 + C (4 * (p : ℂ) ^ 2 - 2)) p
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [eval_add, eval_pow, eval_X, eval_C]
    ring
  have h0 := integral_eq_zero_of_hasDerivAt_of_integrable hD hF'i hFi
  have hG := integrable_poly_modG 1 p
  simp only [eval_one, one_mul] at hG
  have hG2 := integrable_poly_modG (X ^ 2) p
  simp only [eval_pow, eval_X] at hG2
  have hsplit : (fun y : ℝ => ((y : ℂ) ^ 2 + 4 * (p : ℂ) ^ 2 - 2) * modG p y) =
      fun y : ℝ => (y : ℂ) ^ 2 * modG p y - (2 - 4 * (p : ℂ) ^ 2) * modG p y := by
    funext y; ring
  rw [hsplit, integral_sub hG2 (hG.const_mul _), integral_const_mul] at h0
  exact sub_eq_zero.mp h0

/-- **Wigner function of the first excited state.** For `φ(x) = x e^{-x²/2}` and `ħ = 1`,
`W(x,p) = (x² + p² - 1/2) e^{-x²-p²}/√π`. -/
theorem wigner_first_excited (φ : 𝓢(ℝ, ℂ))
    (hφ : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ)) (x p : ℝ) :
    wigner 1 φ x p =
      (((x ^ 2 + p ^ 2 - 1 / 2) * Real.exp (-(x ^ 2) - p ^ 2) / Real.sqrt Real.pi : ℝ) : ℂ) := by
  have hPt : ∀ y : ℝ, wignerCorr φ x y * Complex.exp (((p * y / 1 : ℝ) : ℂ) * Complex.I) =
      ((Real.exp (-(x ^ 2)) : ℝ) : ℂ) *
        ((x : ℂ) ^ 2 * modG p y - (1 / 4 : ℂ) * ((y : ℂ) ^ 2 * modG p y)) := by
    intro y
    simp only [wignerCorr, hφ, Complex.conj_ofReal, modG]
    push_cast
    have e1 : ∀ (A B : ℂ) (a b c : ℂ), A * Complex.exp a * (B * Complex.exp b) * Complex.exp c =
        A * B * Complex.exp (a + b + c) := by
      intro A B a b c; rw [Complex.exp_add, Complex.exp_add]; ring
    rw [e1, show ∀ T : ℂ, Complex.exp (-(x : ℂ) ^ 2) * ((x : ℂ) ^ 2 * Complex.exp T -
        1 / 4 * ((y : ℂ) ^ 2 * Complex.exp T)) =
        ((x : ℂ) ^ 2 - 1 / 4 * (y : ℂ) ^ 2) * Complex.exp (-(x : ℂ) ^ 2 + T) from
      fun T => by rw [Complex.exp_add]; ring]
    exact congrArg₂ (· * ·) (by ring) (congrArg Complex.exp (by ring))
  have hG := integrable_poly_modG 1 p
  simp only [eval_one, one_mul] at hG
  have hG2 := integrable_poly_modG (X ^ 2) p
  simp only [eval_pow, eval_X] at hG2
  rw [wigner, integral_congr_ae (Filter.Eventually.of_forall hPt), integral_const_mul,
    integral_sub (hG.const_mul _) (hG2.const_mul _), integral_const_mul, integral_const_mul,
    integral_sq_modG, integral_modG]
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hss : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have hReal : (2 * Real.pi * 1)⁻¹ * (Real.exp (-(x ^ 2)) * ((x ^ 2 - 1 / 4 * (2 - 4 * p ^ 2)) *
      (2 * Real.sqrt Real.pi * Real.exp (-(p ^ 2))))) =
      (x ^ 2 + p ^ 2 - 1 / 2) * Real.exp (-(x ^ 2) - p ^ 2) / Real.sqrt Real.pi := by
    rw [sub_eq_add_neg (-(x ^ 2)), Real.exp_add]
    generalize Real.sqrt Real.pi = r at hs hss ⊢
    rw [← hss]
    field_simp
    ring
  rw [← hReal]
  push_cast
  ring

/-- **The `n = 1` Laguerre formula.** For the normalised first excited state
`ψ(x) = √2 π^{-1/4} x e^{-x²/2}` and `ħ = 1`, `W₁(x,p) = π⁻¹ (2(x² + p²) - 1) e^{-x²-p²}`,
i.e. `-π⁻¹ L₁(2(x² + p²)) e^{-x²-p²}` with `L₁(u) = 1 - u`. -/
theorem wigner_first_excited_normalized (ψ : 𝓢(ℝ, ℂ))
    (hψ : ∀ x : ℝ, ψ x =
      ((Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) * (x * Real.exp (-(x ^ 2) / 2)) : ℝ) : ℂ))
    (x p : ℝ) :
    wigner 1 ψ x p =
      (((2 * (x ^ 2 + p ^ 2) - 1) * Real.exp (-(x ^ 2) - p ^ 2) / Real.pi : ℝ) : ℂ) := by
  obtain ⟨φ, hφ⟩ := exists_schwartz_poly_gaussian X (1 / 2) 0 (by norm_num)
  have hφ' : ∀ x : ℝ, φ x = ((x * Real.exp (-(x ^ 2) / 2) : ℝ) : ℂ) := by
    intro x
    rw [hφ, eval_X]
    push_cast
    congr 2
    ring
  set c : ℝ := Real.sqrt 2 * Real.pi ^ (-(1 / 4 : ℝ)) with hc
  have hEq : ψ = (c : ℂ) • φ := by
    ext y
    rw [hψ, smul_apply, smul_eq_mul, hφ', ← Complex.ofReal_mul]
  have hc2 : ‖(c : ℂ)‖ ^ 2 = 2 / Real.sqrt Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, hc, mul_pow, Real.sq_sqrt (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le, Real.sqrt_eq_rpow,
      show (-(1 / 4 : ℝ)) * ((2 : ℕ) : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg Real.pi_pos.le]
    ring
  rw [hEq, wigner_smul, hc2, wigner_first_excited φ hφ']
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hss : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  rw [← Complex.ofReal_mul]
  congr 1
  generalize Real.sqrt Real.pi = r at hs hss ⊢
  rw [← hss]
  field_simp

end Coelestis.QuantumDynamics
