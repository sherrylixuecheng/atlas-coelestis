import Coelestis.QuantumFieldTheory.SchwingerClockwiseContour

/-!
# Removal of the spinor proper-time lower cutoff

The complex exponential Taylor estimates control the subtracted
hyperbolic factor on a disk around zero. Along positive real proper time
this yields a bound linear in proper time, uniform through the clockwise
field boundary. The omitted interval therefore has a quadratic bound in
the lower cutoff. It can be removed together with the field rotation.

Dunne, arXiv:hep-th/0406216, Eqs. (1.18) and (1.23)–(1.25).
Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Topology Interval

namespace Coelestis.QuantumFieldTheory

private theorem schwinger_small_sinh_lower (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ‖z‖ / 2 ≤ ‖Complex.sinh z‖ := by
  let e (w : ℂ) := Complex.exp w - 1 - w
  have hb (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖e w‖ ≤ ‖w‖ ^ 2 :=
    Complex.norm_exp_sub_one_sub_id_le hw
  have hz₁ : ‖z‖ ≤ 1 := hz.trans (by norm_num)
  have hEq : Complex.sinh z - z = (e z - e (-z)) / 2 := by
    unfold Complex.sinh e
    ring
  have hErr : ‖Complex.sinh z - z‖ ≤ ‖z‖ ^ 2 := by
    rw [hEq, norm_div]
    have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [hTwo, div_le_iff₀ two_pos]
    have hNeg := hb (-z) (by simpa only [norm_neg] using hz₁)
    rw [norm_neg] at hNeg
    linarith only [norm_sub_le (e z) (e (-z)), hb z hz₁, hNeg]
  have h := norm_sub_norm_le z (Complex.sinh z)
  rw [norm_sub_rev] at h
  have hsq : ‖z‖ ^ 2 ≤ ‖z‖ / 2 := by
    nlinarith only [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  linarith only [h, hErr, hsq]

private theorem schwinger_small_cosh_error (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Complex.cosh z - (1 + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 4 := by
  let e (w : ℂ) := Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6)
  have hb (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖e w‖ ≤ ‖w‖ ^ 4 := by
    have h := Complex.exp_bound (n := 4) hw (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h
    exact h.trans (by nlinarith only [pow_nonneg (norm_nonneg w) 4])
  have hEq : Complex.cosh z - (1 + z ^ 2 / 2) = (e z + e (-z)) / 2 := by
    unfold Complex.cosh e
    ring
  rw [hEq, norm_div]
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hTwo, div_le_iff₀ two_pos]
  have hNeg := hb (-z) (by simpa only [norm_neg] using hz)
  rw [norm_neg] at hNeg
  linarith only [norm_add_le (e z) (e (-z)), hb z hz, hNeg]

private theorem schwinger_small_sinh_error (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖Complex.sinh z - (z + z ^ 3 / 6)‖ ≤ ‖z‖ ^ 5 := by
  let e (w : ℂ) := Complex.exp w - (1 + w + w ^ 2 / 2 + w ^ 3 / 6 + w ^ 4 / 24)
  have hb (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖e w‖ ≤ ‖w‖ ^ 5 := by
    have h := Complex.exp_bound (n := 5) hw (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
    norm_num at h
    exact h.trans (by nlinarith only [pow_nonneg (norm_nonneg w) 5])
  have hEq : Complex.sinh z - (z + z ^ 3 / 6) = (e z - e (-z)) / 2 := by
    unfold Complex.sinh e
    ring
  rw [hEq, norm_div]
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hTwo, div_le_iff₀ two_pos]
  have hNeg := hb (-z) (by simpa only [norm_neg] using hz)
  rw [norm_neg] at hNeg
  linarith only [norm_sub_le (e z) (e (-z)), hb z hz, hNeg]

private theorem schwinger_subtraction_numerator_bound (A B C : ℂ) (R : ℝ)
    (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ 2 * R) (hC : ‖C‖ ≤ R) (hR : 0 ≤ R) :
    ‖A - B - C‖ ≤ 6 * R := by
  have h₁ := norm_sub_le (A - B) C
  have h₂ := norm_sub_le A B
  linarith only [h₁, h₂, hA, hB, hC, hR]

/-- The vacuum and charge subtractions leave a quartic remainder
uniformly on a complex punctured disk around zero. -/
theorem schwinger_complex_heat_subtraction_bound (z : ℂ) (hz : ‖z‖ ≤ 1 / 2)
    (hz0 : z ≠ 0) :
    ‖z * Complex.cosh z / Complex.sinh z - 1 - z ^ 2 / 3‖ ≤ 12 * ‖z‖ ^ 4 := by
  let r := ‖z‖
  let A := z * (Complex.cosh z - (1 + z ^ 2 / 2))
  let B := (1 + z ^ 2 / 3) * (Complex.sinh z - (z + z ^ 3 / 6))
  let C := z ^ 5 / 18
  have hr : 0 < r := norm_pos_iff.mpr hz0
  have hr₁ : r ≤ 1 := hz.trans (by norm_num)
  have hSinh := schwinger_small_sinh_lower z hz
  have hSinh₀ : 0 < ‖Complex.sinh z‖ := (half_pos hr).trans_le hSinh
  have hS₀ := norm_pos_iff.mp hSinh₀
  have hA : ‖A‖ ≤ r ^ 5 := by
    rw [show r ^ 5 = r * r ^ 4 by ring]
    exact (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (schwinger_small_cosh_error z hr₁) hr.le)
  have hThree : ‖(3 : ℂ)‖ = 3 := by norm_num
  have hCoef : ‖(1 : ℂ) + z ^ 2 / 3‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one, norm_div, norm_pow, hThree]
    have hsq : r ^ 2 ≤ 1 := by
      simpa using (sq_le_sq₀ hr.le zero_le_one).mpr hr₁
    linarith only [hsq]
  have hB : ‖B‖ ≤ 2 * r ^ 5 := by
    rw [show ‖B‖ = ‖(1 : ℂ) + z ^ 2 / 3‖ *
      ‖Complex.sinh z - (z + z ^ 3 / 6)‖ from norm_mul _ _]
    exact mul_le_mul hCoef (schwinger_small_sinh_error z hr₁) (norm_nonneg _) (by norm_num)
  have hC : ‖C‖ ≤ r ^ 5 := by
    have hEighteen : ‖(18 : ℂ)‖ = 18 := by norm_num
    simp only [C, norm_div, norm_pow, hEighteen]
    exact div_le_self (pow_nonneg hr.le 5) (by norm_num)
  have hNum : ‖A - B - C‖ ≤ 6 * r ^ 5 :=
    schwinger_subtraction_numerator_bound A B C (r ^ 5) hA hB hC (pow_nonneg hr.le 5)
  have hExact :
      z * Complex.cosh z / Complex.sinh z - 1 - z ^ 2 / 3 =
        (A - B - C) / Complex.sinh z := by
    dsimp only [A, B, C]
    field_simp [hS₀] <;> ring
  rw [hExact, norm_div]
  calc
    _ ≤ (6 * r ^ 5) / (r / 2) := div_le_div₀ (by positivity) hNum (half_pos hr) hSinh
    _ = 12 * ‖z‖ ^ 4 := by change _ = 12 * r ^ 4; field_simp [hr.ne'] <;> ring

private theorem schwinger_small_kernel_bound (K : ℂ) (m A x : ℝ)
    (hK : K ≠ 0) (hA : 0 < A) (hKA : ‖K‖ ≤ A)
    (hx : 0 ≤ x) (hAx : x ≤ 1 / (2 * A)) :
    ‖schwingerMagneticProperTimeKernel K m (x : ℂ)‖ ≤
      (12 * A ^ 4 / (8 * Real.pi ^ 2)) * x := by
  rcases hx.eq_or_lt with h | hx₀
  · rw [← h]
    simp [schwingerMagneticProperTimeKernel]
  let z := K * (x : ℂ)
  have hz : ‖z‖ ≤ A * x := by
    have hNorm : ‖z‖ = ‖K‖ * x := by
      dsimp only [z]
      rw [norm_mul, Complex.norm_of_nonneg hx]
    rw [hNorm]
    exact mul_le_mul_of_nonneg_right hKA hx
  have hAx' : A * x ≤ 1 / 2 := by
    have h := (le_div_iff₀ (mul_pos two_pos hA)).mp hAx
    nlinarith only [h]
  have hz₀ : z ≠ 0 := mul_ne_zero hK (Complex.ofReal_ne_zero.mpr hx₀.ne')
  have hCore := schwinger_complex_heat_subtraction_bound z (hz.trans hAx') hz₀
  have hExp : ‖Complex.exp (-(m : ℂ) ^ 2 * (x : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.norm_exp,
      Complex.ofReal_re]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg m)) hx)
  have hPref : ‖-(Complex.exp (-(m : ℂ) ^ 2 * (x : ℂ)) /
      (8 * (Real.pi : ℂ) ^ 2 * (x : ℂ) ^ 3))‖ ≤ 1 / (8 * Real.pi ^ 2 * x ^ 3) := by
    rw [norm_neg, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
    have hEight : ‖(8 : ℂ)‖ = 8 := by norm_num
    rw [hEight, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_of_nonneg hx]
    exact div_le_div_of_nonneg_right hExp (by positivity)
  have hPow : ‖z‖ ^ 4 ≤ (A * x) ^ 4 := by gcongr
  unfold schwingerMagneticProperTimeKernel
  rw [norm_mul]
  calc
    _ ≤ (1 / (8 * Real.pi ^ 2 * x ^ 3)) * (12 * (A * x) ^ 4) :=
      mul_le_mul hPref (hCore.trans (mul_le_mul_of_nonneg_left hPow (by norm_num)))
        (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero, hx₀.ne'] <;> ring

private theorem schwinger_small_clockwise_kernel_bound (b m x ε : ℝ) (hb : 0 < b)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hx : 0 ≤ x) (hxa : x ≤ 1 / (2 * (1 + b))) :
    ‖schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * I) m (x : ℂ)‖ ≤
      (12 * (1 + b) ^ 4 / (8 * Real.pi ^ 2)) * x := by
  let K : ℂ := (ε : ℂ) - (b : ℂ) * I
  have hK : K ≠ 0 := by
    intro H
    have h := congrArg Complex.im H
    have h' : -b = 0 := by simpa [K, Complex.mul_im] using h
    exact (neg_ne_zero.mpr hb.ne') h'
  have hKA : ‖K‖ ≤ 1 + b := by
    have H := norm_sub_le (ε : ℂ) ((b : ℂ) * I)
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hε,
      Complex.norm_of_nonneg hb.le] at H
    exact H.trans (add_le_add_left hε₁ b)
  exact schwinger_small_kernel_bound K m (1 + b) x hK
    (add_pos zero_lt_one hb) hKA hx hxa

private theorem schwinger_kernel_real_path_measurable (K : ℂ) (m : ℝ) :
    Measurable (fun x : ℝ => schwingerMagneticProperTimeKernel K m (x : ℂ)) := by
  unfold schwingerMagneticProperTimeKernel
  fun_prop

/-- The discarded interval is quadratic in its width uniformly for
clockwise parameters in `[0,1]`. -/
theorem schwinger_clockwise_lower_interval_bound (b m cutoff ε : ℝ) (hb : 0 < b)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hCutoff : 0 ≤ cutoff) (hCutoffa : cutoff ≤ 1 / (2 * (1 + b))) :
    ‖∫ x in 0..cutoff, schwingerMagneticProperTimeKernel
        ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ)‖ ≤
      (12 * (1 + b) ^ 4 / (8 * Real.pi ^ 2)) * cutoff ^ 2 := by
  let C := 12 * (1 + b) ^ 4 / (8 * Real.pi ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hNorm (x : ℝ) (hx : x ∈ Set.uIoc 0 cutoff) :
      ‖schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * I) m (x : ℂ)‖ ≤ C * cutoff := by
    have hx' := uIoc_subset_uIcc hx
    rw [Set.uIcc_of_le hCutoff] at hx'
    exact (schwinger_small_clockwise_kernel_bound b m x ε hb hε hε₁ hx'.1
      (hx'.2.trans hCutoffa)).trans (mul_le_mul_of_nonneg_left hx'.2 hC)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hNorm
  rw [sub_zero, abs_of_nonneg hCutoff] at h
  exact h.trans_eq (by dsimp only [C]; ring)

/-- At each positive clockwise parameter the subtracted kernel is
absolutely integrable on the entire positive real axis. -/
theorem schwinger_clockwise_full_real_integrable (b m ε : ℝ) (hm : 0 < m) (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ => schwingerMagneticProperTimeKernel
      ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ)) (Set.Ioi 0) := by
  let K : ℂ := (ε : ℂ) - (b : ℂ) * I
  let A := 1 + ‖K‖
  let a := 1 / (2 * A)
  let f (x : ℝ) := schwingerMagneticProperTimeKernel K m (x : ℂ)
  let C := 12 * A ^ 4 / (8 * Real.pi ^ 2)
  have hK : K ≠ 0 := by
    intro H
    have h := congrArg Complex.re H
    have h' : ε = 0 := by simpa [K, Complex.mul_re] using h
    exact hε.ne' h'
  have hA : 0 < A := by dsimp only [A]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have ha : 0 < a := div_pos zero_lt_one (mul_pos two_pos hA)
  have hKA : ‖K‖ ≤ A := le_add_of_nonneg_left zero_le_one
  have hBig : IntegrableOn f (Set.Ioi a) :=
    schwinger_clockwise_real_integrable b m a ε hm ha hε
  have hSmall : IntegrableOn f (Set.Ioc 0 a) := by
    have hConst : IntegrableOn (fun _ : ℝ => C * a) (Set.Ioc 0 a) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mp intervalIntegrable_const
    apply hConst.mono'
    · exact (schwinger_kernel_real_path_measurable K m).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_)
      exact (schwinger_small_kernel_bound K m A x hK hA hKA hx.1.le hx.2).trans
        (mul_le_mul_of_nonneg_left hx.2 hC)
  exact Ioc_union_Ioi_eq_Ioi ha.le ▸ hSmall.union hBig

private theorem schwinger_clockwise_small_interval_limit (b m a : ℝ) (hb : 0 < b)
    (ha : 0 < a) (har : a ≤ 1 / (2 * (1 + b))) (hap : a ≤ Real.pi / (2 * b)) :
    Tendsto (fun ε : ℝ => ∫ x in 0..a, schwingerMagneticProperTimeKernel
        ((ε : ℂ) - (b : ℂ) * I) m (x : ℂ))
      (𝓝[>] 0) (𝓝 (∫ x in 0..a, schwingerProperTimeKernel b m (x : ℂ))) := by
  let C := 12 * (1 + b) ^ 4 / (8 * Real.pi ^ 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * a)
  · exact Eventually.of_forall fun ε =>
      (schwinger_kernel_real_path_measurable _ m).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.zero_lt_one)] with ε hε hε₁
    refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le ha.le] at hx
    exact (schwinger_small_clockwise_kernel_bound b m x ε hb
      (show 0 < ε from hε).le hε₁.le hx.1.le (hx.2.trans har)).trans
        (mul_le_mul_of_nonneg_left hx.2 hC)
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun x hx => ?_
    rw [Set.uIoc_of_le ha.le] at hx
    have hPos : 0 < b * x := mul_pos hb hx.1
    have hHalf : b * (Real.pi / (2 * b)) = Real.pi / 2 := by
      field_simp [hb.ne'] <;> ring
    have hHi := mul_le_mul_of_nonneg_left (hx.2.trans hap) hb.le
    rw [hHalf] at hHi
    have hlt : b * x < Real.pi := by linarith only [hHi, Real.pi_pos]
    apply schwinger_electric_kernel_clockwise_boundary
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hPos hlt).ne'

private theorem schwinger_electric_interval_imaginary_zero (b m d : ℝ) :
    (∫ x in 0..d, schwingerProperTimeKernel b m (x : ℂ)).im = 0 := by
  let f (x : ℝ) := -(Real.exp (-m ^ 2 * x) / (8 * Real.pi ^ 2 * x ^ 3)) *
    (b * x * Real.cos (b * x) / Real.sin (b * x) - 1 + (b * x) ^ 2 / 3)
  have h (x : ℝ) : schwingerProperTimeKernel b m (x : ℂ) = (f x : ℂ) := by
    dsimp only [schwingerProperTimeKernel, f]
    push_cast <;> rfl
  simp_rw [h]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-- The clockwise boundary of the full positive-real-axis integral
recovers twice the causal imaginary density. -/
theorem schwinger_clockwise_full_decay (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    Tendsto (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m 0 ε).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (schwingerCausalProperTimeDecay b m 0)) := by
  let a := min (1 / (2 * (1 + b))) (Real.pi / (2 * b))
  have ha : 0 < a := lt_min (div_pos zero_lt_one (by positivity))
    (div_pos Real.pi_pos (mul_pos two_pos hb))
  have hap : a ≤ Real.pi / (2 * b) := min_le_right _ _
  let V (ε : ℝ) := ∫ x in 0..a, schwingerMagneticProperTimeKernel
    ((ε : ℂ) - (b : ℂ) * I) m (x : ℂ)
  have hV := schwinger_clockwise_small_interval_limit b m a hb ha (min_le_left _ _) hap
  have hIm : Tendsto (fun ε => 2 * (V ε).im) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((Complex.continuous_im.tendsto _).comp hV).const_mul 2
    simpa only [Function.comp_def, schwinger_electric_interval_imaginary_zero, mul_zero] using h
  have hTail := schwinger_clockwise_infinite_decay b m a hb hm ha hap
  have hEq : schwingerCausalProperTimeDecay b m a = schwingerCausalProperTimeDecay b m 0 := by
    rw [(schwinger_causal_proper_time_decay b m a hb).2, (schwinger_causal_proper_time_decay b m 0 hb).2]
  rw [hEq] at hTail
  have hT : Tendsto (fun ε => 2 * (V ε).im + 2 * (schwingerClockwiseInfiniteIntegral b m a ε).im)
      (𝓝[>] 0) (𝓝 (schwingerCausalProperTimeDecay b m 0)) := by
    simpa only [zero_add] using hIm.add hTail
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε
  have h := intervalIntegral.integral_interval_add_Ioi
    (schwinger_clockwise_full_real_integrable b m ε hm hε)
    (schwinger_clockwise_real_integrable b m a ε hm ha hε)
  have H : V ε + schwingerClockwiseInfiniteIntegral b m a ε =
      schwingerClockwiseInfiniteIntegral b m 0 ε := h
  rw [← H, Complex.add_im, mul_add]

/-- Small nonnegative lower cutoffs can be removed jointly with the
positive clockwise rotation parameter. -/
theorem schwinger_clockwise_joint_lower_cutoff (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    Tendsto (fun v : ℝ × ℝ => 2 * (schwingerClockwiseInfiniteIntegral b m v.2 v.1).im)
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[≥] (0 : ℝ))) (𝓝 (schwingerCausalProperTimeDecay b m 0)) := by
  let l := (𝓝[>] (0 : ℝ)) ×ˢ (𝓝[≥] (0 : ℝ))
  let a := 1 / (2 * (1 + b))
  let C := 12 * (1 + b) ^ 4 / (8 * Real.pi ^ 2)
  let V (v : ℝ × ℝ) := ∫ x in 0..v.2, schwingerMagneticProperTimeKernel
    ((v.1 : ℂ) - (b : ℂ) * I) m (x : ℂ)
  have ha : 0 < a := div_pos zero_lt_one (by positivity)
  have hFirst : Tendsto Prod.fst l (𝓝[>] (0 : ℝ)) := tendsto_fst
  have hSecond : Tendsto Prod.snd l (𝓝[≥] (0 : ℝ)) := tendsto_snd
  have hFirstSmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < 1 := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.zero_lt_one)] with ε hε hε₁
    exact ⟨hε, hε₁⟩
  have hFirstEv : ∀ᶠ v : ℝ × ℝ in l, 0 < v.1 ∧ v.1 < 1 := hFirst.eventually hFirstSmall
  have hSecondSmall : ∀ᶠ cutoff : ℝ in 𝓝[≥] (0 : ℝ), 0 ≤ cutoff ∧ cutoff < a := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ici 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)] with cutoff hCutoff hCutoffa
    exact ⟨hCutoff, hCutoffa⟩
  have hSecondEv : ∀ᶠ v : ℝ × ℝ in l, 0 ≤ v.2 ∧ v.2 < a := hSecond.eventually hSecondSmall
  have hV : Tendsto V l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun v : ℝ × ℝ => C * v.2 ^ 2)
    · filter_upwards [hFirstEv, hSecondEv] with v h1 h2
      exact schwinger_clockwise_lower_interval_bound b m v.2 v.1 hb h1.1.le h1.2.le h2.1 h2.2.le
    · have h := ((hSecond.mono_right nhdsWithin_le_nhds).pow 2).const_mul C
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using h
  have hVIm : Tendsto (fun v => 2 * (V v).im) l (𝓝 0) := by
    simpa only [Complex.zero_im, mul_zero, Function.comp_apply] using
      (((Complex.continuous_im.tendsto _).comp hV).const_mul 2)
  have hFull := (schwinger_clockwise_full_decay b m hb hm).comp hFirst
  have h := hFull.sub hVIm
  refine (by simpa only [sub_zero, Function.comp_apply] using h :
    Tendsto (fun v => 2 * (schwingerClockwiseInfiniteIntegral b m 0 v.1).im -
      2 * (V v).im) l (𝓝 (schwingerCausalProperTimeDecay b m 0))).congr' ?_
  filter_upwards [hFirstEv, hSecondEv] with v h1 h2
  have h := intervalIntegral.integral_Ioi_sub_Ioi
    (schwinger_clockwise_full_real_integrable b m v.1 hm h1.1) h2.1
  have H : schwingerClockwiseInfiniteIntegral b m 0 v.1 -
      schwingerClockwiseInfiniteIntegral b m v.2 v.1 = V v := h
  rw [← H, Complex.sub_im]
  ring

end Coelestis.QuantumFieldTheory
