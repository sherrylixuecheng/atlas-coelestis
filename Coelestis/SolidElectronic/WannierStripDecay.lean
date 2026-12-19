import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# BS-10 · Exponential Wannier decay from a periodic holomorphic Bloch gauge

For an orbital component of a one-dimensional Bloch frame, assume its gauge has a
periodic holomorphic extension to a strip about the real Brillouin zone. The Wannier
amplitude at lattice cell `n` is a Fourier coefficient. Shift its integration contour
up for nonnegative `n` and down for negative `n`; the vertical sides cancel by periodicity.
This proves the decay implication. Constructing the holomorphic gauge from an isolated
band, including its existence for a continuum periodic Schrödinger operator, is outside
this result.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set
open scoped Interval

/-- Cell amplitude of one Wannier orbital component, using the positive Fourier phase. -/
noncomputable def wannierStripCoeff (u : ℂ → ℂ) (n : ℤ) : ℂ :=
  (∫ x : ℝ in 0..(2 * Real.pi), u x * Complex.exp ((n : ℂ) * I * x)) / (2 * Real.pi)

private theorem wannierIntegrand_periodic (u : ℂ → ℂ)
    (hper : Function.Periodic u (2 * Real.pi : ℂ)) (n : ℤ) :
    Function.Periodic (fun z : ℂ => u z * Complex.exp ((n : ℂ) * I * z))
      (2 * Real.pi : ℂ) := by
  intro z
  dsimp only
  rw [hper z, mul_add, Complex.exp_add]
  have he : Complex.exp ((n : ℂ) * I * (2 * Real.pi)) = 1 := by
    rw [show (n : ℂ) * I * (2 * Real.pi) = n * (2 * Real.pi * I) by ring,
      Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, one_zpow]
  rw [he, mul_one]

/-- A periodic gauge holomorphic on the closed strip of half-width `a > 0` and bounded by
`M` on its two horizontal edges yields `|w_n| ≤ M exp(-a |n|)` for every lattice cell. -/
theorem norm_wannierStripCoeff_le (u : ℂ → ℂ) {a M : ℝ} (ha : 0 < a)
    (hper : Function.Periodic u (2 * Real.pi : ℂ))
    (hu : DifferentiableOn ℂ u {z | |z.im| ≤ a})
    (hM : ∀ x y : ℝ, |y| = a → ‖u (x + y * I)‖ ≤ M) (n : ℤ) :
    ‖wannierStripCoeff u n‖ ≤ M * Real.exp (-a * |(n : ℝ)|) := by
  let y := if 0 ≤ n then a else -a
  have hy : |y| = a := by unfold y; split_ifs <;> simp [ha.le]
  have hyphase : -(n : ℝ) * y = -a * |(n : ℝ)| := by
    unfold y
    split_ifs with h
    · rw [abs_of_nonneg (by exact_mod_cast h)]; ring
    · rw [abs_of_neg (by exact_mod_cast lt_of_not_ge h)]; ring
  let f := fun z : ℂ => u z * Complex.exp ((n : ℂ) * I * z)
  have hperF := wannierIntegrand_periodic u hper n
  have hind : DifferentiableOn ℂ f {z | |z.im| ≤ a} :=
    hu.mul (by fun_prop)
  let w : ℂ := 2 * Real.pi + y * I
  have hwr : w.re = 2 * Real.pi := by simp [w, mul_re]
  have hwi : w.im = y := by simp [w, mul_im]
  have hrect : DifferentiableOn ℂ f
      ([[((0 : ℂ).re), w.re]] ×ℂ [[((0 : ℂ).im), w.im]]) := by
    apply hind.mono
    intro z hz
    have hz' : z.im ∈ [[0, y]] := by simpa only [zero_im, hwi] using! hz.2
    have hyl := (abs_le.mp (le_of_eq hy)).1
    have hyu := (abs_le.mp (le_of_eq hy)).2
    have hsmall : [[0, y]] ⊆ Icc (-a) a :=
      uIcc_subset_Icc (by simp [ha.le]) ⟨hyl, hyu⟩
    exact abs_le.mpr (hsmall hz')
  have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f 0 w hrect
  have hside : (fun z : ℝ => f ((2 * Real.pi : ℂ) + z * I)) = fun z : ℝ => f (z * I) := by
    funext z
    rw [add_comm]
    exact hperF (z * I)
  simp only [zero_re, zero_im, hwr, hwi, ofReal_zero, zero_mul, add_zero, zero_add,
    ofReal_mul, ofReal_ofNat] at hc
  rw [hside, add_sub_cancel_right] at hc
  have hshift := sub_eq_zero.mp hc
  have hnorm : ‖∫ x : ℝ in 0..(2 * Real.pi), f (x + y * I)‖ ≤
      (M * Real.exp (-a * |(n : ℝ)|)) * |2 * Real.pi - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x _
    have hexp : ‖Complex.exp ((n : ℂ) * I * (x + y * I))‖ =
        Real.exp (-a * |(n : ℝ)|) := by
      rw [Complex.norm_exp, ← hyphase]
      simp [mul_re, mul_im]
    rw [show f (x + y * I) = _ by rfl, norm_mul, hexp]
    exact mul_le_mul_of_nonneg_right (hM x y hy) (Real.exp_nonneg _)
  have hp : 0 < 2 * Real.pi := by positivity
  have hpc : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [← ofReal_ofNat, ← ofReal_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp]
  unfold wannierStripCoeff
  change ‖(∫ x : ℝ in 0..(2 * Real.pi), f x) / (2 * (Real.pi : ℂ))‖ ≤ _
  rw [hshift, norm_div, hpc, div_le_iff₀ hp]
  simpa [abs_of_pos hp] using hnorm

end Coelestis.SolidElectronic
