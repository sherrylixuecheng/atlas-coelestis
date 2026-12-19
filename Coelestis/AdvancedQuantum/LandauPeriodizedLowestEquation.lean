import Coelestis.AdvancedQuantum.LandauPeriodizedGaussian

/-!
# QA-19 · Covariant lowest-level equation for magnetic periodization

The Gaussian periods and both first derivatives converge locally with a
common summable Gaussian majorant. Flux quantization and the choice of
oscillator center tie each vertical momentum to its translated center.
Termwise differentiation then gives the covariant annihilation equation
(∂x + i ∂y + 2αx)ψ = 0 for the actual periodized series.
The magnetic Laplacian domain and completeness of torus eigenstates remain
separate.
-/

set_option autoImplicit false
open Complex Set
namespace Coelestis.AdvancedQuantum

private theorem landauLowest_term_norm (α Lx Ly center : ℝ) (N j n : ℤ) (x y : ℝ) :
    ‖landauGaussianTerm α Lx Ly center N j n x y‖ =
      Real.exp (-α * (x - center - (n : ℝ) * Lx) ^ 2) := by
  rw [landauGaussianTerm, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal,
    mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]

private theorem landau_periodized_derivative_majorant
    (α Lx center x₀ : ℝ) (hα : 0 < α) (hLx : 0 < Lx) :
    ∃ M : ℤ → ℝ, Summable M ∧
      ∀ (x : ℝ), x ∈ Ioo (x₀ - 1) (x₀ + 1) → ∀ n : ℤ,
        2 * α * (|x| + |x - center - (n : ℝ) * Lx|) *
          Real.exp (-α * (x - center - (n : ℝ) * Lx) ^ 2) ≤ M n := by
  let C := 2 * α * (|x₀| + 2) + 4
  let R := |x₀ - center| + 1
  let M (n : ℤ) := C * Real.exp (α / 2 * R ^ 2) *
    Real.exp (-(α / 4) * ((n : ℝ) * Lx) ^ 2)
  have hg := landau_periodized_gaussian_absolute (α / 4) Lx 0 0 1 0 0 0
    (by positivity) hLx
  have hNorm (n : ℤ) : ‖landauGaussianTerm (α / 4) Lx 0 0 1 0 n 0 0‖ =
      Real.exp (-(α / 4) * ((n : ℝ) * Lx) ^ 2) := by
    simpa only [sub_zero, zero_sub, neg_sq, neg_div] using
      landauLowest_term_norm (α / 4) Lx 0 0 1 0 n 0 0
  simp_rw [hNorm] at hg
  refine ⟨M, hg.mul_left _, ?_⟩
  intro x hx n
  let t := x - center - (n : ℝ) * Lx
  have hxD : |x - x₀| ≤ 1 := by
    rw [abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hxAbs : |x| ≤ |x₀| + 1 := by
    calc
      |x| = |x - x₀ + x₀| := by rw [sub_add_cancel]
      _ ≤ |x - x₀| + |x₀| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hxR : |x - center| ≤ R := by
    calc
      |x - center| = |(x - x₀) + (x₀ - center)| := by congr 1; ring
      _ ≤ |x - x₀| + |x₀ - center| := abs_add_le _ _
      _ ≤ R := by dsimp [R]; linarith
  have hxSq : (x - center) ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs (x - center)]
    exact pow_le_pow_left₀ (abs_nonneg _) hxR 2
  have htAbs : |t| ≤ 1 + t ^ 2 := by
    nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCoeff : 2 * α * (|x| + |t|) ≤ C * (1 + α / 2 * t ^ 2) := by
    dsimp [C]
    nlinarith only [mul_le_mul_of_nonneg_left hxAbs (show 0 ≤ 2 * α by positivity),
      mul_le_mul_of_nonneg_left htAbs (show 0 ≤ 2 * α by positivity),
      mul_nonneg (show 0 ≤ 2 * α * (|x₀| + 2) by positivity)
        (show 0 ≤ α / 2 * t ^ 2 by positivity)]
  have hSplit : -(α / 2) * t ^ 2 ≤ α / 2 * R ^ 2 - α / 4 * ((n : ℝ) * Lx) ^ 2 := by
    have hp : ((n : ℝ) * Lx) ^ 2 / 2 - (x - center) ^ 2 ≤ t ^ 2 := by
      dsimp [t]
      nlinarith only [sq_nonneg (2 * (x - center) - (n : ℝ) * Lx)]
    nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ α / 2 by positivity),
      mul_le_mul_of_nonneg_left hxSq (show 0 ≤ α / 2 by positivity)]
  change 2 * α * (|x| + |t|) * Real.exp (-α * t ^ 2) ≤ M n
  calc
    _ ≤ C * Real.exp (α / 2 * t ^ 2) * Real.exp (-α * t ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact hCoeff.trans (mul_le_mul_of_nonneg_left
        (by simpa [add_comm] using Real.add_one_le_exp (α / 2 * t ^ 2)) hC)
    _ = C * Real.exp (-(α / 2) * t ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ M n := by
      dsimp [M]
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
      linarith only [hSplit]

/-- The actual convergent lowest-level series satisfies the first-order
magnetic equation under flux quantization and the matching center. -/
theorem landau_periodized_lowest_equation
    (α Lx Ly center : ℝ) (N j : ℤ) (x y : ℝ)
    (hα : 0 < α) (hLx : 0 < Lx) (hLy : Ly ≠ 0)
    (hCenter : 2 * Real.pi * (j : ℝ) / Ly = 2 * α * center)
    (hFlux : 2 * Real.pi * (N : ℝ) / Ly = 2 * α * Lx) :
    deriv (fun u => landauPeriodizedGaussian α Lx Ly center N j u y) x +
      Complex.I * deriv (landauPeriodizedGaussian α Lx Ly center N j x) y +
      (↑(2 * α * x) : ℂ) * landauPeriodizedGaussian α Lx Ly center N j x y = 0 := by
  let f := landauGaussianTerm α Lx Ly center N j
  let X (n : ℤ) (u v : ℝ) : ℂ :=
    (↑(-2 * α * (u - center - (n : ℝ) * Lx)) : ℂ) * f n u v
  let Y (n : ℤ) (u v : ℝ) : ℂ :=
    I * (↑(2 * α * (center + (n : ℝ) * Lx)) : ℂ) * f n u v
  have hfreq (n : ℤ) (v : ℝ) :
      2 * Real.pi * ((j + N * n : ℤ) : ℝ) * v / Ly =
        (2 * α * (center + (n : ℝ) * Lx)) * v := by
    push_cast
    have he := (div_eq_iff hLy).mp hCenter
    have hf := (div_eq_iff hLy).mp hFlux
    apply (div_eq_iff hLy).mpr
    linear_combination v * he + ((n : ℝ) * v) * hf
  have dx (n : ℤ) (u : ℝ) : HasDerivAt (fun w => f n w y) (X n u y) u := by
    have hg (w : ℝ) : HasDerivAt (fun v : ℝ => v - center - (n : ℝ) * Lx) 1 w :=
      ((hasDerivAt_id w).sub_const center).sub_const _
    have hq : HasDerivAt (fun v : ℝ => -α * (v - center - (n : ℝ) * Lx) ^ 2)
        (-2 * α * (u - center - (n : ℝ) * Lx)) u := by
      convert ((hg u).pow 2).const_mul (-α) using 1
      simp [Pi.pow_apply] <;> ring
    have hd := (hq.exp.ofReal_comp).mul_const
      (Complex.exp (I * ((2 * Real.pi * (j + N * n : ℤ) * y / Ly : ℝ) : ℂ)))
    apply hd.congr_deriv
    simp only [X, f, landauGaussianTerm, Complex.ofReal_mul]
    ring
  have dy (n : ℤ) (v : ℝ) : HasDerivAt (f n x) (Y n x v) v := by
    let ω := 2 * α * (center + (n : ℝ) * Lx)
    have hlin := (((hasDerivAt_id v).const_mul ω).ofReal_comp.const_mul I).cexp
    have hd := hlin.const_mul (↑(Real.exp (-α * (x - center - (n : ℝ) * Lx)^2)) : ℂ)
    convert hd using 1
    · funext w
      simp only [f, landauGaussianTerm, hfreq, ω, id_eq]
    · simp only [Y, f, landauGaussianTerm, hfreq, ω, id_eq]
      ring
  have hfNorm (n : ℤ) (u v : ℝ) : ‖f n u v‖ =
      Real.exp (-α * (u - center - (n : ℝ) * Lx) ^ 2) := by
    exact landauLowest_term_norm α Lx Ly center N j n u v
  obtain ⟨M, hM, hMajor⟩ := landau_periodized_derivative_majorant α Lx center x hα hLx
  have hx : x ∈ Ioo (x - 1) (x + 1) := ⟨by linarith, by linarith⟩
  have hX (n : ℤ) (u : ℝ) (hu : u ∈ Ioo (x - 1) (x + 1)) : ‖X n u y‖ ≤ M n := by
    simp only [X, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg,
      show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hα, hfNorm]
    apply le_trans _ (hMajor u hu n)
    gcongr <;> linarith [abs_nonneg u]
  have hY (n : ℤ) (v : ℝ) : ‖Y n x v‖ ≤ M n := by
    simp only [Y, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hα, hfNorm]
    apply le_trans _ (hMajor x hx n)
    gcongr
    have h := abs_sub x (x - center - (n : ℝ) * Lx)
    have he : center + (n : ℝ) * Lx = x - (x - center - (n : ℝ) * Lx) := by ring
    simpa only [← he] using h
  have h0 : Summable (fun n => f n x y) :=
    (landau_periodized_gaussian_absolute α Lx Ly center N j x y hα hLx).of_norm
  have Hx := hasDerivAt_tsum_of_isPreconnected hM isOpen_Ioo
    (convex_Ioo (x - 1) (x + 1)).isPreconnected (fun n u _ => dx n u) hX hx h0 hx
  have Hy := hasDerivAt_tsum hM dy hY h0 y
  have sX : Summable (fun n => X n x y) := Summable.of_norm_bounded hM (fun n => hX n x hx)
  have sY : Summable (fun n => I * Y n x y) :=
    (Summable.of_norm_bounded hM (fun n => hY n y)).mul_left _
  have sF : Summable (fun n => (↑(2 * α * x) : ℂ) * f n x y) := h0.mul_left _
  change deriv (fun u => ∑' n, f n u y) x + I * deriv (fun v => ∑' n, f n x v) y +
    (↑(2 * α * x) : ℂ) * (∑' n, f n x y) = 0
  rw [Hx.deriv, Hy.deriv, ← tsum_mul_left, ← tsum_mul_left,
    ← sX.tsum_add sY, ← (sX.add sY).tsum_add sF]
  have hz (n : ℤ) : X n x y + I * Y n x y + (↑(2 * α * x) : ℂ) * f n x y = 0 := by
    dsimp [X, Y]
    push_cast
    linear_combination (2 * (α : ℂ) * ((center : ℂ) + (n : ℂ) * (Lx : ℂ)) * f n x y) *
      Complex.I_sq
  simp only [hz, tsum_zero]

end Coelestis.AdvancedQuantum
