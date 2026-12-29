import Coelestis.SolidElectronic.WannierStripDecay
import Mathlib.MeasureTheory.Integral.Prod

/-!
# BS-15 · Two-dimensional Wannier decay from separate analytic strips

For one scalar component of a two-dimensional Bloch frame, assume joint
continuity on the real zone and a periodic holomorphic extension in
each coordinate while the other stays real. Both strips have half-width
`a > 0`, with a common bound on their horizontal edges. First shift the
one-dimensional Fourier integral of either coordinate. Fubini identifies
the two integration orders, giving both directional estimates for the
same coefficient. The bound with the larger absolute lattice index
implies exponential decay in the sum of the absolute indices at rate
`a/2`.

The separate hypotheses do not require a joint complex extension.
Constructing a Bloch frame from vanishing Chern numbers and deriving
these strip assumptions from a periodic Hamiltonian are separate steps.
For the localization setting, see Brouder et al., Phys. Rev. Lett. 98,
046402 (2007), arXiv:cond-mat/0606726.
-/

set_option autoImplicit false

open Complex MeasureTheory Set

namespace Coelestis.SolidElectronic

/-- Two angular-period Fourier transforms, first in the first coordinate. -/
noncomputable def wannierTwoDimensionalCoeff (U : ℂ → ℂ → ℂ) (m n : ℤ) : ℂ :=
  wannierStripCoeff (fun y => wannierStripCoeff (fun x => U x y) m) n

private theorem wannier_interval_swap (K : ℝ → ℝ → ℂ) (T : ℝ) (hT : 0 ≤ T)
    (hK : Continuous (Function.uncurry K)) :
    (∫ y in 0..T, ∫ x in 0..T, K x y) = ∫ x in 0..T, ∫ y in 0..T, K x y := by
  have hClosed : IntegrableOn (Function.uncurry K) (Icc 0 T ×ˢ Icc 0 T) :=
    hK.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hInt : IntegrableOn (Function.uncurry K) (uIoc 0 T ×ˢ uIoc 0 T) := by
    simp only [uIoc_of_le hT]
    exact hClosed.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact (intervalIntegral_intervalIntegral_swap hInt).symm

private theorem wannier_stripCoeff_mul_const (u : ℂ → ℂ) (m : ℤ) (c : ℂ) :
    wannierStripCoeff u m * c =
      ∫ x : ℝ in 0..(2 * Real.pi), u x * Complex.exp ((m : ℂ) * I * x) * c / (2 * Real.pi) := by
  unfold wannierStripCoeff
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr
  intro x _
  exact div_mul_eq_mul_div₀ _ _ _

set_option maxHeartbeats 500000 in
theorem wannier_two_dimensional_coeff_swap (U : ℂ → ℂ → ℂ)
    (hU : Continuous (fun p : ℝ × ℝ => U p.1 p.2)) (m n : ℤ) :
    wannierTwoDimensionalCoeff U m n = wannierTwoDimensionalCoeff (fun x y => U y x) n m := by
  let T : ℝ := 2 * Real.pi
  let C : ℂ := 2 * (Real.pi : ℂ)
  let phase (j : ℤ) (x : ℝ) := Complex.exp ((j : ℂ) * I * x)
  let K (x y : ℝ) := U x y * phase m x * phase n y / C
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hPhase (j : ℤ) : Continuous (phase j) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hK : Continuous (Function.uncurry K) := by
    change Continuous (fun p : ℝ × ℝ => U p.1 p.2 * phase m p.1 * phase n p.2 / C)
    exact ((hU.mul ((hPhase m).comp continuous_fst)).mul ((hPhase n).comp continuous_snd)).div_const C
  have hinnerX (y : ℝ) :
      wannierStripCoeff (fun x => U x y) m * phase n y = ∫ x in 0..T, K x y :=
    wannier_stripCoeff_mul_const (fun x => U x y) m (phase n y)
  have hinnerY (x : ℝ) :
      wannierStripCoeff (fun y => U x y) n * phase m x = ∫ y in 0..T, K x y := by
    trans ∫ y in 0..T, U x y * phase n y * phase m x / C
    · exact wannier_stripCoeff_mul_const (fun y => U x y) n (phase m x)
    apply intervalIntegral.integral_congr
    intro y _
    change U x y * phase n y * phase m x / C = U x y * phase m x * phase n y / C
    rw [mul_right_comm (U x y) (phase n y) (phase m x)]
  have hx : (∫ y in 0..T, wannierStripCoeff (fun x => U x y) m * phase n y) =
      ∫ y in 0..T, ∫ x in 0..T, K x y :=
    intervalIntegral.integral_congr (fun y _ => hinnerX y)
  have hy : (∫ x in 0..T, wannierStripCoeff (fun y => U x y) n * phase m x) =
      ∫ x in 0..T, ∫ y in 0..T, K x y :=
    intervalIntegral.integral_congr (fun x _ => hinnerY x)
  change ((∫ y in 0..T, wannierStripCoeff (fun x => U x y) m * phase n y) / C) =
    ((∫ x in 0..T, wannierStripCoeff (fun y => U x y) n * phase m x) / C)
  exact congrArg (fun z : ℂ => z / C) (hx.trans ((wannier_interval_swap K T hT hK).trans hy.symm))

private theorem norm_strip_coeff_of_real_bound (F : ℂ → ℂ) (n : ℤ) (B : ℝ)
    (hB : ∀ x : ℝ, ‖F x‖ ≤ B) : ‖wannierStripCoeff F n‖ ≤ B := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hpc : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [← ofReal_ofNat, ← ofReal_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp]
  unfold wannierStripCoeff
  rw [norm_div, hpc, div_le_iff₀ hp]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => F x * Complex.exp ((n : ℂ) * I * x)) (a := 0) (b := 2 * Real.pi)
    (C := B) (fun x _ => by
      have hphase : ‖Complex.exp ((n : ℂ) * I * x)‖ = 1 := by
        rw [Complex.norm_exp]
        simp [Complex.mul_re, Complex.mul_im]
      simpa only [norm_mul, hphase, mul_one] using hB x)
  simpa only [sub_zero, abs_of_pos hp] using h

theorem wannier_two_dimensional_strip_decay (U : ℂ → ℂ → ℂ) {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M)
    (hU : Continuous (fun p : ℝ × ℝ => U p.1 p.2))
    (hpx : ∀ y : ℝ, Function.Periodic (fun z => U z y) (2 * Real.pi : ℂ))
    (hpy : ∀ x : ℝ, Function.Periodic (fun z => U x z) (2 * Real.pi : ℂ))
    (hax : ∀ y : ℝ, DifferentiableOn ℂ (fun z => U z y) {z | |z.im| ≤ a})
    (hay : ∀ x : ℝ, DifferentiableOn ℂ (fun z => U x z) {z | |z.im| ≤ a})
    (hbx : ∀ x y s : ℝ, |s| = a → ‖U (x + s * I) y‖ ≤ M)
    (hby : ∀ x y s : ℝ, |s| = a → ‖U x (y + s * I)‖ ≤ M) (m n : ℤ) :
    ‖wannierTwoDimensionalCoeff U m n‖ ≤ M * Real.exp (-(a / 2) * (|(m : ℝ)| + |(n : ℝ)|)) := by
  have hm : ‖wannierTwoDimensionalCoeff U m n‖ ≤ M * Real.exp (-a * |(m : ℝ)|) :=
    norm_strip_coeff_of_real_bound _ _ _ fun y =>
      norm_wannierStripCoeff_le _ ha (hpx y) (hax y) (fun x z hz => hbx x y z hz) m
  have hn : ‖wannierTwoDimensionalCoeff U m n‖ ≤ M * Real.exp (-a * |(n : ℝ)|) := by
    rw [wannier_two_dimensional_coeff_swap U hU m n]
    exact norm_strip_coeff_of_real_bound _ _ _ fun x =>
      norm_wannierStripCoeff_le _ ha (hpy x) (hay x) (fun y z hz => hby x y z hz) n
  by_cases hmn : |(m : ℝ)| ≤ |(n : ℝ)|
  · refine hn.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    have h := mul_le_mul_of_nonneg_left hmn ha.le
    nlinarith
  · refine hm.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM)
    have h := mul_le_mul_of_nonneg_left (le_of_not_ge hmn) ha.le
    nlinarith

end Coelestis.SolidElectronic
