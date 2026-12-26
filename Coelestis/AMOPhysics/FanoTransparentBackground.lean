import Coelestis.AMOPhysics.FanoFlatContinuum
import Mathlib.Tactic

/-!
# AM-53 · The elastic Fano profile and a transparent background

`fano_flat_continuum_profile` divides by `|B − 1|²`, where `B = e^{2iδ}` is the background elastic
`S`-matrix. For unit-modulus `B` and reduced detuning `ε` the unnormalized elastic quantity is
`|B (ε − i)/(ε + i) − 1|² = ((2 − 2 Re B) ε² − 4 Im B ε + 2 + 2 Re B)/(1 + ε²)`.
It has a real zero exactly when `B ≠ 1`. At `B = 1` it is the Lorentzian `4/(1 + ε²)`, which is not
a constant multiple of any Fano profile with finite real parameter. The normalized identity is
false at `B = 1` with Lean's convention `x / 0 = 0`, so `B ≠ 1` cannot be dropped.

Assumptions: one channel, elastic background, energies inside the flat band.
Proof sketch: compare real and imaginary parts and use `|B| = 1`.

Catalogue id: AM-53. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.AMOPhysics

private theorem detuning_add_I_ne_zero (ε : ℝ) : (ε : ℂ) + I ≠ 0 := by
  intro h
  have hIm := congrArg Complex.im h
  simp at hIm

/-- Unnormalized elastic profile, valid for every unit-modulus background including `B = 1`. -/
theorem fano_elastic_unnormalized_profile (B : ℂ) (ε : ℝ) (hB : Complex.normSq B = 1) :
    Complex.normSq (B * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1) =
      ((2 - 2 * B.re) * ε ^ 2 - 4 * B.im * ε + (2 + 2 * B.re)) / (1 + ε ^ 2) := by
  have hDen := detuning_add_I_ne_zero ε
  have hForm : B * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1 =
      (B * ((ε : ℂ) - I) - ((ε : ℂ) + I)) / ((ε : ℂ) + I) := by
    rw [sub_div, div_self hDen, mul_div_assoc]
  have hTop : Complex.normSq (B * ((ε : ℂ) - I) - ((ε : ℂ) + I)) =
      (2 - 2 * B.re) * ε ^ 2 - 4 * B.im * ε + (2 + 2 * B.re) := by
    rw [Complex.normSq_apply] at hB ⊢
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    linear_combination (ε ^ 2 + 1) * hB
  have hBottom : Complex.normSq ((ε : ℂ) + I) = 1 + ε ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hForm, Complex.normSq_div, hTop, hBottom]

/-- A transparent background gives a Lorentzian. -/
theorem fano_transparent_background_lorentzian (ε : ℝ) :
    Complex.normSq (1 * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1) = 4 / (1 + ε ^ 2) := by
  rw [fano_elastic_unnormalized_profile 1 ε (by simp)]
  norm_num

/-- The elastic profile has an exact real zero if and only if the background is not transparent. -/
theorem fano_elastic_zero_iff (B : ℂ) (hB : Complex.normSq B = 1) :
    (∃ ε : ℝ, Complex.normSq (B * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1) = 0) ↔ B ≠ 1 := by
  constructor
  · rintro ⟨ε, hZero⟩ hOne
    subst hOne
    rw [fano_transparent_background_lorentzian ε] at hZero
    have hPos : (0 : ℝ) < 4 / (1 + ε ^ 2) := by positivity
    exact hPos.ne' hZero
  · intro hNe
    have hUnit : B.re * B.re + B.im * B.im = 1 := by rwa [Complex.normSq_apply] at hB
    have hRe : 1 - B.re ≠ 0 := by
      intro h
      have hReOne : B.re = 1 := by linarith
      have hIm : B.im = 0 := by
        rw [hReOne] at hUnit
        exact mul_self_eq_zero.mp (by linarith)
      exact hNe (Complex.ext (by simpa using hReOne) (by simpa using hIm))
    refine ⟨B.im / (1 - B.re), ?_⟩
    rw [fano_elastic_unnormalized_profile B _ hB]
    have hTop : (2 - 2 * B.re) * (B.im / (1 - B.re)) ^ 2 - 4 * B.im * (B.im / (1 - B.re)) +
        (2 + 2 * B.re) = 0 := by
      have hQuotient := div_mul_cancel₀ B.im hRe
      have hProduct : B.im * (B.im / (1 - B.re)) = 1 + B.re :=
        mul_right_cancel₀ hRe (by linear_combination B.im * hQuotient + hUnit)
      linear_combination 2 * (B.im / (1 - B.re)) * hQuotient - 2 * hProduct
    rw [hTop, zero_div]

/-- Counterexample to dropping `B ≠ 1` in the normalized identity. -/
theorem fano_normalized_profile_requires_nontrivial_background :
    ¬ ∀ (B : ℂ) (ε : ℝ), Complex.normSq B = 1 →
      Complex.normSq ((B * (((ε : ℂ) - I) / ((ε : ℂ) + I)) - 1) / (B - 1)) =
        ((fanoElasticResidue B).re + ε) ^ 2 / (1 + ε ^ 2) := by
  intro h
  have hOne := h 1 1 (by simp)
  simp only [sub_self, div_zero, map_zero, fanoElasticResidue, Complex.zero_re] at hOne
  norm_num at hOne

end Coelestis.AMOPhysics
