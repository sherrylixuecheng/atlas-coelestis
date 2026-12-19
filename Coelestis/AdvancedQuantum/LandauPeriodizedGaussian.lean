import Mathlib

/-!
# QA-19 · Convergent lowest-Landau Gaussian on a magnetic torus

Periodize the translated lowest-oscillator Gaussian over one magnetic
residue class. The series converges absolutely, is periodic around the
vertical cycle, and transforms by the required magnetic phase around the
horizontal cycle. The integer shift in the Fourier label per horizontal
cycle is the number of flux quanta. The self-adjoint magnetic Hamiltonian,
termwise PDE verification and completeness of the periodized levels remain.
-/

set_option autoImplicit false

open Complex

namespace Coelestis.AdvancedQuantum

/-- A single magnetic-translation term in a periodized lowest-Landau state. -/
noncomputable def landauGaussianTerm (α Lx Ly center : ℝ) (N j n : ℤ) (x y : ℝ) : ℂ :=
  (↑(Real.exp (-α * (x - center - (n : ℝ) * Lx)^2)) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * (j + N * n : ℤ) * y / Ly : ℝ) : ℂ))

/-- A periodized Gaussian of one magnetic Fourier residue class. -/
noncomputable def landauPeriodizedGaussian (α Lx Ly center : ℝ) (N j : ℤ) (x y : ℝ) : ℂ :=
  ∑' n : ℤ, landauGaussianTerm α Lx Ly center N j n x y

/-- Absolute convergence by a geometric majorant in both directions of the lattice. -/
theorem landau_periodized_gaussian_absolute (α Lx Ly center : ℝ) (N j : ℤ)
    (x y : ℝ) (hα : 0 < α) (hLx : 0 < Lx) :
    Summable (fun n : ℤ => ‖landauGaussianTerm α Lx Ly center N j n x y‖) := by
  have hNorm (n : ℤ) : ‖landauGaussianTerm α Lx Ly center N j n x y‖ =
      Real.exp (-α * (x - center - (n : ℝ) * Lx)^2) := by
    rw [landauGaussianTerm, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal,
      mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  simp_rw [hNorm]
  rw [summable_int_iff_summable_nat_and_neg]
  let q := Real.exp (-(α * Lx^2 / 2))
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hGeom : Summable (fun n : ℕ => Real.exp (α * (x - center)^2) * q ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _
  have hMaj (n : ℕ) (η : ℝ) (hη : η^2 = 1) :
      Real.exp (-α * (x - center - η * (n : ℝ) * Lx)^2) ≤
        Real.exp (α * (x - center)^2) * q ^ n := by
    have hqpow : q ^ n = Real.exp (-(α * Lx^2 / 2) * n) := by
      dsimp only [q]
      exact (Real.exp_mul_natCast _ n).symm
    rw [hqpow, ← Real.exp_add, Real.exp_le_exp]
    have hn : (n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by simpa [pow_two] using Nat.le_mul_self n)
    have hsq := sq_nonneg (2 * (x - center) - η * (n : ℝ) * Lx)
    have hηn : (η * (n : ℝ) * Lx)^2 = (n : ℝ)^2 * Lx^2 := by simp [mul_pow, hη]
    have hB : (n : ℝ)^2 * Lx^2 / 2 - (x - center)^2 ≤
        (x - center - η * (n : ℝ) * Lx)^2 := by
      nlinarith only [hsq, hηn]
    have hB' : (n : ℝ) * Lx^2 / 2 - (x - center)^2 ≤
        (x - center - η * (n : ℝ) * Lx)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg Lx)]
    nlinarith [mul_le_mul_of_nonneg_left hB' hα.le]
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hGeom
    simpa using hMaj n 1 (by norm_num)
  · refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hGeom
    simpa using hMaj n (-1) (by norm_num)

/-- Integer Fourier modes give exact periodicity around the vertical torus cycle. -/
theorem landau_periodized_gaussian_vertical (α Lx Ly center : ℝ) (N j : ℤ) (x y : ℝ)
    (hLy : Ly ≠ 0) :
    landauPeriodizedGaussian α Lx Ly center N j x (y + Ly) =
      landauPeriodizedGaussian α Lx Ly center N j x y := by
  unfold landauPeriodizedGaussian landauGaussianTerm
  apply tsum_congr
  intro n
  have hFreq : (Complex.I * ((2 * Real.pi * (j + N * n : ℤ) * (y + Ly) / Ly : ℝ) : ℂ)) =
      Complex.I * ((2 * Real.pi * (j + N * n : ℤ) * y / Ly : ℝ) : ℂ) +
        (j + N * n : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hLy]
    <;> ring
  rw [hFreq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Horizontal translation costs precisely the magnetic phase for N flux quanta. -/
theorem landau_periodized_gaussian_horizontal
    (α Lx Ly center : ℝ) (N j : ℤ) (x y : ℝ) :
    landauPeriodizedGaussian α Lx Ly center N j (x + Lx) y =
      Complex.exp (Complex.I * ((2 * Real.pi * (N : ℝ) * y / Ly : ℝ) : ℂ)) *
        landauPeriodizedGaussian α Lx Ly center N j x y := by
  let P := Complex.exp (Complex.I * ((2 * Real.pi * (N : ℝ) * y / Ly : ℝ) : ℂ))
  change (∑' n : ℤ, landauGaussianTerm α Lx Ly center N j n (x + Lx) y) =
    P * ∑' n : ℤ, landauGaussianTerm α Lx Ly center N j n x y
  rw [← tsum_mul_left]
  calc
    _ = ∑' n : ℤ, landauGaussianTerm α Lx Ly center N j (n + 1) (x + Lx) y :=
      ((Equiv.addRight (1 : ℤ)).tsum_eq
        (fun n : ℤ => landauGaussianTerm α Lx Ly center N j n (x + Lx) y)).symm
    _ = _ := by
      apply tsum_congr
      intro n
      have hCenter : x + Lx - center - ((n + 1 : ℤ) : ℝ) * Lx =
        x - center - (n : ℝ) * Lx := by push_cast; ring
      have hFreq :
          Complex.I * ((2 * Real.pi * (j + N * (n + 1) : ℤ) * y / Ly : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi * (j + N * n : ℤ) * y / Ly : ℝ) : ℂ) +
            Complex.I * ((2 * Real.pi * (N : ℝ) * y / Ly : ℝ) : ℂ) := by
        push_cast
        ring
      rw [landauGaussianTerm, hCenter, hFreq, Complex.exp_add]
      simp only [landauGaussianTerm, P]
      ring

end Coelestis.AdvancedQuantum
