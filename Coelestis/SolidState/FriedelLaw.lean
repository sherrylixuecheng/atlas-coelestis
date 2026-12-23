import Mathlib

/-!
# SS-38 · Friedel's law for point scatterers with real form factors

**Theory.** The kinematic structure factor of a finite set of scatterers at positions `r j`
with atomic form factors `f j h` is F(h) = Σ_j f_j(h) exp(2πi ⟨h, r_j⟩). When every form
factor is real and even in the scattering vector, F(−h) is the complex conjugate of F(h), so
the diffracted intensities of a Friedel pair agree: |F(−h)|² = |F(h)|² (Friedel's law).

**Setting and assumptions.** A finite index set of scatterers; positions and scattering vectors
in any real inner product space; form factors `f j : E → ℂ`. The physical assumptions are the
explicit hypotheses `hReal` (no imaginary part: no anomalous dispersion at `h`) and `hEven`
(f_j(−h) = f_j(h), e.g. a form factor depending only on |h|).

**Version.** Finite sum of point scatterers, kinematic (single-scattering) approximation.

**Results.**
* `friedel_conj`: F(−h) = conj F(h).
* `friedel_intensity`: ‖F(−h)‖² = ‖F(h)‖².
* `friedel_fails_of_complex`: with one complex (anomalous) form factor the law can fail; two
  scatterers in one dimension with f = (1, i) give |F(1)| = 0 and |F(−1)| = 2.

**Proof sketch.** conj exp(iθ) = exp(−iθ) and ⟨−h, r⟩ = −⟨h, r⟩, term by term.

**Not covered.** The continuum version for a real electron density (Fourier transform of a real
function), dynamical diffraction, the anomalous-dispersion terms f′ and f″ themselves, and
Bijvoet-pair analysis.

Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open Complex
open scoped RealInnerProductSpace ComplexConjugate

/-- Structure factor of scatterers with form factors `f j h` at positions `r j`:
`F(h) = Σ_j f_j(h) exp(2πi ⟨h, r_j⟩)`. -/
noncomputable def formStructureFactor {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ι → E → ℂ) (r : ι → E) (h : E) : ℂ :=
  ∑ j, f j h * cexp (((2 * Real.pi * ⟪h, r j⟫ : ℝ) : ℂ) * I)

/-- Friedel's law: for real form factors that are even in the scattering vector,
`F(−h) = conj F(h)`. -/
theorem friedel_conj {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ι → E → ℂ) (r : ι → E) (h : E)
    (hReal : ∀ j, conj (f j h) = f j h) (hEven : ∀ j, f j (-h) = f j h) :
    formStructureFactor f r (-h) = conj (formStructureFactor f r h) := by
  unfold formStructureFactor
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, hReal j, hEven j, ← Complex.exp_conj]
  congr 2
  simp only [inner_neg_left, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Friedel's law for intensities: `|F(−h)|² = |F(h)|²`. -/
theorem friedel_intensity {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : ι → E → ℂ) (r : ι → E) (h : E)
    (hReal : ∀ j, conj (f j h) = f j h) (hEven : ∀ j, f j (-h) = f j h) :
    ‖formStructureFactor f r (-h)‖ ^ 2 = ‖formStructureFactor f r h‖ ^ 2 := by
  rw [friedel_conj f r h hReal hEven, Complex.norm_conj]

/-- With a complex (anomalous) form factor Friedel's law can fail: two scatterers on a line,
form factors `1` and `i` (both even in `h`), positions `0` and `1/4`, give `‖F(−1)‖ ≠ ‖F(1)‖`. -/
theorem friedel_fails_of_complex :
    ∃ (f : Fin 2 → ℝ → ℂ) (r : Fin 2 → ℝ) (h : ℝ), (∀ j, f j (-h) = f j h) ∧
      ‖formStructureFactor f r (-h)‖ ≠ ‖formStructureFactor f r h‖ := by
  refine ⟨![fun _ => 1, fun _ => I], ![0, 1 / 4], 1, fun j => by fin_cases j <;> rfl, ?_⟩
  have hPlus : cexp (((2 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ) * I) = I := by
    have : (((2 * Real.pi * (1 / 4 : ℝ) : ℝ) : ℂ) * I) = ((Real.pi / 2 : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hMinus : cexp (((-(2 * Real.pi * (1 / 4 : ℝ)) : ℝ) : ℂ) * I) = -I := by
    have : (((-(2 * Real.pi * (1 / 4 : ℝ)) : ℝ) : ℂ) * I) = ((-(Real.pi / 2) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hF1 : formStructureFactor ![fun _ => (1 : ℂ), fun _ => I] ![(0 : ℝ), 1 / 4] 1 = 0 := by
    simp only [formStructureFactor, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply', conj_trivial, one_mul, mul_zero]
    rw [hPlus]
    simp
  have hF2 : formStructureFactor ![fun _ => (1 : ℂ), fun _ => I] ![(0 : ℝ), 1 / 4] (-1) = 2 := by
    simp only [formStructureFactor, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply', conj_trivial, one_mul, mul_zero, neg_mul, mul_neg]
    rw [hMinus]
    simp only [neg_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_neg, Complex.I_mul_I]
    norm_num
  rw [hF1, hF2]
  norm_num

end Coelestis.SolidState
