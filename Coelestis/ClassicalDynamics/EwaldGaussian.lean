import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Gaussian screening on a periodic line (MD-09)

A Gaussian periodically repeated on the unit lattice has a reciprocal Gaussian
series with a shift-dependent phase. The width is positive. The proof completes
the square in Mathlib's quadratic Poisson summation formula. Superposition gives
Gaussian screening of finitely many charges and neutrality removes the constant
mode.

This formalizes the Gaussian-density step in Ewald summation. The three-dimensional
Coulomb energy, self term and boundary corrections remain separate.
-/

open scoped BigOperators
open Complex

namespace Coelestis.ClassicalDynamics

set_option autoImplicit false

/-- Screening Gaussian summed over the real-space images of a unit periodic cell. -/
noncomputable def gaussianImages (a x : ℝ) : ℂ :=
  ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * ((n : ℂ) + (x : ℂ)) ^ 2)

/-- The Fourier factor of a screening Gaussian, including the phase of the mode. -/
noncomputable def gaussianMode (a x : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * (k : ℂ) ^ 2 +
    2 * (Real.pi : ℂ) * I * (k : ℂ) * (x : ℂ))

/-- The direct Gaussian image sum equals its reciprocal-lattice series. -/
theorem gaussianImages_eq_reciprocal {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gaussianImages a x = 1 / (a : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, gaussianMode a x k :=
by
  have haC : 0 < (a : ℂ).re := by simpa using ha
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  let b : ℂ := -(a : ℂ) * (x : ℂ)
  let c : ℂ := -(Real.pi : ℂ) * (a : ℂ) * (x : ℂ) ^ 2
  have hDirect (n : ℤ) :
      -(Real.pi : ℂ) * (a : ℂ) * ((n : ℂ) + (x : ℂ)) ^ 2 =
        c + (-(Real.pi : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (n : ℂ)) := by
    dsimp [b, c]
    ring
  have hRecip (k : ℤ) :
      c + (-(Real.pi : ℂ) / (a : ℂ) * ((k : ℂ) + I * b) ^ 2) =
        -(Real.pi : ℂ) / (a : ℂ) * (k : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * I * (k : ℂ) * (x : ℂ) := by
    dsimp [b, c]
    field_simp
    ring_nf
    rw [I_sq]
    ring
  unfold gaussianImages gaussianMode
  simp_rw [hDirect, Complex.exp_add c, tsum_mul_left]
  rw [Complex.tsum_exp_neg_quadratic haC b]
  rw [← mul_assoc, mul_comm (Complex.exp c), mul_assoc, ← tsum_mul_left]
  simp_rw [← Complex.exp_add, hRecip]

/-- For finitely many charges the image representation equals the sum of their shifted
reciprocal series. Each series uses the same screening width. -/
theorem screenedGaussian_eq_reciprocal {ι : Type*} [Fintype ι] {a : ℝ} (ha : 0 < a)
    (q : ι → ℂ) (r : ι → ℝ) (x : ℝ) :
    (∑ i, q i * gaussianImages a (x - r i)) =
      (∑ i, q i * (1 / (a : ℂ) ^ (1 / 2 : ℂ) * ∑' k : ℤ, gaussianMode a (x - r i) k)) := by
  simp_rw [gaussianImages_eq_reciprocal ha]

/-- The zero reciprocal mode of the Gaussian-screened density vanishes in a neutral cell. -/
theorem screenedGaussian_zeroMode {ι : Type*} [Fintype ι] (a : ℝ)
    (q : ι → ℂ) (r : ι → ℝ) (hNeutral : ∑ i, q i = 0) :
    (∑ i, q i * gaussianMode a (r i) 0) = 0 := by
  simpa [gaussianMode] using hNeutral

end Coelestis.ClassicalDynamics
