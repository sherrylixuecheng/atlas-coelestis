import Coelestis.AdvancedQuantum.LandauPeriodizedGaussian

/-! # QA-19 · Periodized lowest-Landau Gaussian on a concrete torus

Witness (W): the torus `Lx = 2`, `Ly = 3`, Gaussian width `α = 1`, `N = 1` flux quantum,
residue `j = 1`, at the generic point `(x, y) = (1/2, 1)`; all three theorems (absolute
convergence, vertical periodicity, horizontal magnetic phase) are applied there.

Known answers (K): the `n = 0` term at the Gaussian centre and `y = 0` equals `1`; the
`n = 1` term at `x = center + Lx` equals `1` (the translated Gaussian peak); and at
`y = Ly/4` the Fourier phase of the `j = 1` term is `exp(iπ/2) = i`.
-/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

-- Known answer: the untranslated term at its centre and `y = 0`.
example : landauGaussianTerm 1 2 3 0 1 1 0 0 0 = 1 := by
  simp [landauGaussianTerm]

-- Known answer: the `n = 1` translate peaks at `x = center + Lx`.
example : landauGaussianTerm 1 2 3 5 1 1 1 7 0 = 1 := by
  simp [landauGaussianTerm]
  norm_num

-- Known answer: at a quarter of the vertical cycle the `j = 1` phase is `i`.
example : landauGaussianTerm 1 2 3 0 1 1 0 0 (3 / 4) = Complex.I := by
  have hArg : (2 * Real.pi * ((1 + 1 * 0 : ℤ) : ℝ) * (3 / 4) / 3 : ℝ) = Real.pi / 2 := by
    push_cast; ring
  simp only [landauGaussianTerm]
  rw [hArg]
  simp only [Int.cast_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [mul_comm, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

-- Witness: absolute convergence at a generic torus point.
example : Summable (fun n : ℤ => ‖landauGaussianTerm 1 2 3 0 1 1 n (1 / 2) 1‖) :=
  landau_periodized_gaussian_absolute 1 2 3 0 1 1 (1 / 2) 1 (by norm_num) (by norm_num)

-- Witness: vertical periodicity at the same point.
example : landauPeriodizedGaussian 1 2 3 0 1 1 (1 / 2) (1 + 3) =
    landauPeriodizedGaussian 1 2 3 0 1 1 (1 / 2) 1 :=
  landau_periodized_gaussian_vertical 1 2 3 0 1 1 (1 / 2) 1 (by norm_num)

-- Witness: the horizontal cycle costs the phase `exp(2π i N y / Ly)` with `N = 1`.
example : landauPeriodizedGaussian 1 2 3 0 1 1 (1 / 2 + 2) 1 =
    Complex.exp (Complex.I * ((2 * Real.pi * ((1 : ℤ) : ℝ) * 1 / 3 : ℝ) : ℂ)) *
      landauPeriodizedGaussian 1 2 3 0 1 1 (1 / 2) 1 :=
  landau_periodized_gaussian_horizontal 1 2 3 0 1 1 (1 / 2) 1

end Coelestis.AdvancedQuantum
