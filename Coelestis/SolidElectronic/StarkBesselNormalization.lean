import Coelestis.SolidElectronic.StarkLadderBasis
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# BS-17 · Exact norm of the Wannier–Stark Bessel states

The integer-order Bessel derivative recurrence makes the derivative of the
squared-modulus sum telescope. Factorial majorants on each bounded interval
justify differentiation of the bilateral sum and translation of the current.
At zero argument only J₀ survives, so the everywhere-constant sum is one.
-/

set_option autoImplicit false
open Complex Filter Metric
open scoped ComplexConjugate ENNReal Topology InnerProductSpace

namespace Coelestis.SolidElectronic

private theorem stark_uniform_bessel_bound (r : ℝ) (hr : 0 ≤ r) :
    ∃ A : ℤ → ℝ, Summable A ∧ (∀ n, 0 ≤ A n) ∧
      ∀ z : ℂ, ‖z‖ ≤ r → ∀ n : ℤ, ‖besselJ (n : ℂ) z‖ ≤ A n := by
  let L := ∑' k : ℕ, ((r / 2) ^ 2) ^ k / (k.factorial : ℝ)
  let a := fun k : ℕ => (r / 2) ^ k / (k.factorial : ℝ) * L
  let A := fun n : ℤ => a n.natAbs
  have ha : Summable a := (Real.summable_pow_div_factorial (r / 2)).mul_right L
  have hA : Summable A := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa [A] using ha, by simpa [A] using ha⟩
  have hL : 0 ≤ L := tsum_nonneg (fun k => by positivity)
  refine ⟨A, hA, fun n => by dsimp [A, a]; positivity, ?_⟩
  have hpos (z : ℂ) (hz : ‖z‖ ≤ r) (n : ℕ) : ‖besselJ (n : ℂ) z‖ ≤ a n := by
    have hrad : ‖z / 2‖ ≤ r / 2 := by
      rw [norm_div]
      norm_num
      exact div_le_div_of_nonneg_right hz (by norm_num)
    have he : ‖-((z / 2) ^ 2)‖ ≤ (r / 2) ^ 2 := by
      rw [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hrad 2
    have hsum : (∑' k : ℕ, ‖-((z / 2) ^ 2)‖ ^ k / (k.factorial : ℝ)) ≤ L :=
      (Real.summable_pow_div_factorial _).tsum_le_tsum
        (fun k => div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) he k) (by positivity))
        (Real.summable_pow_div_factorial _)
    exact (stark_bessel_majorant z n).trans (mul_le_mul
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hrad n) (by positivity))
      hsum (tsum_nonneg (fun k => by positivity)) (by positivity))
  intro z hz n
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · change ‖besselJ ((m : ℤ) : ℂ) z‖ ≤ a (m : ℤ).natAbs
    rw [Int.cast_natCast, Int.natAbs_natCast]
    exact hpos z hz m
  · change ‖besselJ ((-(m : ℤ)) : ℂ) z‖ ≤ a (-(m : ℤ)).natAbs
    rw [besselJ_neg_comm, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    exact hpos (-z) (by simpa only [norm_neg] using hz) m

private theorem norm_sq_deriv_of_difference (f : ℂ → ℂ) (x : ℝ) (d a b : ℂ)
    (hd : HasDerivAt f d (x : ℂ)) (hab : 2 * d = a - b) :
    HasDerivAt (fun y : ℝ => ‖f (y : ℂ)‖ ^ 2)
      ((conj a * f x).re - (conj (f x) * b).re) x := by
  have hr := hd.real_of_complex (z := x)
  have hi : HasDerivAt (fun y : ℝ => (f y).im) d.im x := by
    simpa only [neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] using
      (hd.const_mul (-Complex.I)).real_of_complex (z := x)
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  apply ((hr.mul hr).add (hi.mul hi)).congr_deriv
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  norm_num [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] at hre him
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith only [congrArg (fun v : ℝ => (f x).re * v) hre,
    congrArg (fun v : ℝ => (f x).im * v) him]

private theorem stark_bessel_norm_deriv (n : ℤ) (x : ℝ) :
    let J := fun (k : ℤ) (y : ℝ) => besselJ (k : ℂ) (y : ℂ)
    HasDerivAt (fun y => ‖J n y‖ ^ 2)
      ((conj (J (n - 1) x) * J n x).re - (conj (J n x) * J (n + 1) x).re) x := by
  have hrec : 2 * deriv (besselJ (n : ℂ)) (x : ℂ) =
      besselJ ((n - 1 : ℤ) : ℂ) x - besselJ ((n + 1 : ℤ) : ℂ) x := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_one] using
      two_mul_deriv_besselJ_int n (x : ℂ)
  exact norm_sq_deriv_of_difference (besselJ (n : ℂ)) x _ _ _
    (analyticAt_besselJ_int n (x : ℂ)).differentiableAt.hasDerivAt hrec

/-- The actual integer-order Bessel coefficients have squared norm one
at every real argument. -/
theorem stark_bessel_norm_sum (x : ℝ) :
    (∑' n : ℤ, ‖besselJ (n : ℂ) (x : ℂ)‖ ^ 2) = 1 := by
  let r := |x| + 1
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨A, hA, hAn, hAb⟩ := stark_uniform_bessel_bound r hr.le
  let C := ∑' n : ℤ, A n
  have hC (n : ℤ) : A n ≤ C := hA.le_tsum n (fun j _ => hAn j)
  let J := fun (n : ℤ) (y : ℝ) => besselJ (n : ℂ) (y : ℂ)
  let W := fun (n : ℤ) (y : ℝ) => (conj (J n y) * J (n + 1) y).re
  let G := fun y : ℝ => ∑' n : ℤ, ‖J n y‖ ^ 2
  let shift : ℤ ≃ ℤ :=
    { toFun := fun n => n - 1
      invFun := fun n => n + 1
      left_inv := by intro n; exact sub_add_cancel n 1
      right_inv := by intro n; exact add_sub_cancel_right n 1 }
  have hW (n : ℤ) (y : ℝ) (hy : y ∈ ball (0 : ℝ) r) :
      ‖W n y‖ ≤ A n * C := by
    have hy' : ‖(y : ℂ)‖ ≤ r := by
      simpa [Real.dist_eq, sub_zero, Complex.norm_real, Real.norm_eq_abs] using
        (mem_ball.mp hy).le
    calc
      ‖W n y‖ ≤ ‖conj (J n y) * J (n + 1) y‖ := Complex.abs_re_le_norm _
      _ = ‖J n y‖ * ‖J (n + 1) y‖ := by simp [norm_mul]
      _ ≤ A n * C := mul_le_mul (hAb _ hy' n) ((hAb _ hy' (n + 1)).trans (hC _))
        (norm_nonneg _) (hAn n)
  have hG0 : Summable (fun n : ℤ => ‖J n 0‖ ^ 2) := by
    simpa [J, starkState] using stark_state_summable_sq 0 1 0
  have hd (y : ℝ) (hy : y ∈ ball (0 : ℝ) r) : HasDerivAt G 0 y := by
    have hsum : Summable (fun n : ℤ => (A (n - 1) + A n) * C) :=
      ((hA.comp_injective shift.injective).add hA).mul_right C
    have hterm (n : ℤ) (z : ℝ) :
        HasDerivAt (fun w => ‖J n w‖ ^ 2) (W (n - 1) z - W n z) z := by
      simpa only [W, J, sub_add_cancel] using stark_bessel_norm_deriv n z
    have hbound (n : ℤ) (z : ℝ) (hz : z ∈ ball (0 : ℝ) r) :
        ‖W (n - 1) z - W n z‖ ≤ (A (n - 1) + A n) * C := by
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hW _ _ hz) (hW _ _ hz))
    have hder := hasDerivAt_tsum_of_isPreconnected hsum isOpen_ball isPreconnected_ball
      (fun n z _ => hterm n z) hbound (mem_ball_self hr) hG0 hy
    have hsW : Summable (fun n : ℤ => W n y) :=
      (hA.mul_right C).of_norm_bounded (fun n => hW n y hy)
    have he := Equiv.tsum_eq shift (fun n => W n y)
    change (∑' n : ℤ, W (n - 1) y) = ∑' n : ℤ, W n y at he
    have hsPrev : Summable (fun n : ℤ => W (n - 1) y) :=
      hsW.comp_injective shift.injective
    rw [hsPrev.tsum_sub hsW, he, sub_self] at hder
    exact hder
  have hzero : G 0 = 1 := by
    rw [show G 0 = ∑' n : ℤ, ‖besselJ (n : ℂ) 0‖ ^ 2 by simp [G, J]]
    rw [tsum_eq_single 0]
    · simp [besselJ_zero]
    · intro n hn
      simp [besselJ_zero, Int.cast_ne_zero.mpr hn]
  have he : Set.EqOn G (fun _ => 1) (ball (0 : ℝ) r) :=
    isOpen_ball.eqOn_of_deriv_eq isPreconnected_ball
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (differentiableOn_const _)
      (fun y hy => by rw [(hd y hy).deriv, deriv_const])
      (mem_ball_self hr) hzero
  exact he (by simp [r, Real.dist_eq])

/-- The unscaled Wannier–Stark state already has unit Hilbert-space norm. -/
theorem stark_l2_state_norm_one (t Δ : ℝ) (n : ℤ) : ‖starkL2State t Δ n‖ = 1 := by
  let z := 2 * t / Δ
  let e : ℤ ≃ ℤ :=
    { toFun := fun m => m - n
      invFun := fun m => m + n
      left_inv := by intro m; exact sub_add_cancel m n
      right_inv := by intro m; exact add_sub_cancel_right m n }
  have he := Equiv.tsum_eq e (fun m : ℤ => ‖besselJ (m : ℂ) (z : ℂ)‖ ^ 2)
  have hs : (∑' m : ℤ, ‖starkL2State t Δ n m‖ ^ 2) = 1 := by
    have he' := he.trans (stark_bessel_norm_sum z)
    simpa [e, z, starkL2State, starkState] using he'
  have hn := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (starkL2State t Δ n)
  rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num] at hn
  simp only [Real.rpow_natCast] at hn
  have hsq : ‖starkL2State t Δ n‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [hn, hs, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 hsq

/-- The Hilbert basis is the original family of Bessel site states,
since the common normalization factor is exactly one. -/
theorem stark_hilbert_basis_eq_bessel (t Δ : ℝ) (hΔ : Δ ≠ 0) (n : ℤ) :
    starkHilbertBasis t Δ hΔ n = starkL2State t Δ n := by
  rw [starkHilbertBasis, HilbertBasis.coe_mk]
  change starkUnitState t Δ n = _
  simp [starkUnitState, stark_l2_state_norm_one]

end Coelestis.SolidElectronic
