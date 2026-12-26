import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# QA-21 · Unimodular transfer for a general real potential

Setting: `u'' = q u` on the line, `q` any real function for which the two basic solutions exist as
twice differentiable functions. No piecewise-constant assumption is made.

* `wronskian_transfer_det`: the transfer matrix of the two basic solutions has determinant one.
* `channel_balance_of_det`: a real matrix of determinant one gives channel coefficients with
  `|α|² - |β|² = 1`.
* `current_hasDerivAt_complex_potential`: for a complex potential the current changes at the rate
  `Im q · |ψ|²`, so the balance needs a real potential.

Proof idea: differentiate the Wronskian and the current; the rest is algebra.

Catalogue id QA-21. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- **QA-21 · Determinant one for a general real potential.** Here `C, S` are the solutions with
data
`(1, 0)` and `(0, 1)` at `x₀`, and `C', S'` their derivatives. -/
theorem wronskian_transfer_det (q C C' S S' : ℝ → ℝ) (x₀ : ℝ)
    (hC : ∀ x, HasDerivAt C (C' x) x) (hC' : ∀ x, HasDerivAt C' (q x * C x) x)
    (hS : ∀ x, HasDerivAt S (S' x) x) (hS' : ∀ x, HasDerivAt S' (q x * S x) x)
    (hC₀ : C x₀ = 1) (hC'₀ : C' x₀ = 0) (hS'₀ : S' x₀ = 1) (x : ℝ) :
    C x * S' x - S x * C' x = 1 := by
  have hD : ∀ y, HasDerivAt (fun y => C y * S' y - S y * C' y) 0 y := fun y =>
    (((hC y).mul (hS' y)).sub ((hS y).mul (hC' y))).congr_deriv (by ring)
  have h := is_const_of_deriv_eq_zero
      (fun y => (hD y).differentiableAt) (fun y => (hD y).deriv) x x₀
  simp only [hC₀, hC'₀, hS'₀] at h
  linarith

/-- **QA-21 · Flux balance from determinant one.** -/
theorem channel_balance_of_det (a b c d : ℝ) (hDet : a * d - b * c = 1) :
    Complex.normSq ⟨(a + d) / 2, (b - c) / 2⟩ - Complex.normSq ⟨(a - d) / 2, (-b - c) / 2⟩ = 1 := by
  simp only [Complex.normSq_mk]
  linear_combination hDet

/-- **QA-21 · Current in a complex potential.** If `ψ'' = q ψ` then the current `Im(ψ̄ ψ')` has
derivative `Im q |ψ|²`. -/
theorem current_hasDerivAt_complex_potential (q ψ ψ' : ℝ → ℂ) (x : ℝ)
    (hψ : HasDerivAt ψ (ψ' x) x) (hψ' : HasDerivAt ψ' (q x * ψ x) x) :
    HasDerivAt (fun y => (starRingEnd ℂ (ψ y) * ψ' y).im) ((q x).im * Complex.normSq (ψ x)) x := by
  have hConj : HasDerivAt (fun y => starRingEnd ℂ (ψ y)) (starRingEnd ℂ (ψ' x)) x := hψ.star
  have h := hConj.mul hψ'
  have hIm : HasDerivAt (fun y => (starRingEnd ℂ (ψ y) * ψ' y).im)
      (starRingEnd ℂ (ψ' x) * ψ' x + starRingEnd ℂ (ψ x) * (q x * ψ x)).im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  refine hIm.congr_deriv ?_
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.normSq_apply]
  ring

end Coelestis.AdvancedQuantum
