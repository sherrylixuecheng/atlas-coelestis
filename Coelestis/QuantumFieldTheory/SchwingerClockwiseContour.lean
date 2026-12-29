import Coelestis.QuantumFieldTheory.SchwingerEuclideanHeatTrace
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Integrated clockwise boundary of the spinor proper-time kernel

At positive clockwise continuation parameter the proper-time pole
lattice is below the positive real axis. After multiplying proper
time by the complex field, a finite positive real segment and its
upper indentations fit in a disk in the right half-plane. The
holomorphic primitive on that disk proves equality of the rotated
real and indented path integrals. At a fixed nonzero indentation
radius, compact-path dominated convergence then takes the clockwise
boundary value. The ordered pole limit yields the causal imaginary
part from the rotated real integrals.

At positive mass the real-axis integrals also converge absolutely at
positive continuation parameter. A horizontal contour at fixed positive
height has an integrable tail uniformly through the clockwise boundary.

Dunne, arXiv:hep-th/0406216, Eqs. (1.18) and (1.23)–(1.25),
describes the magnetic and causal electric proper-time formulas.
This result concerns continuation of the renormalized proper-time
integrals. An independent Lorentzian continuum in–out determinant
requires a separate construction.

Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped BigOperators Topology Interval

namespace Coelestis.QuantumFieldTheory

/-- The real-axis integral with `N` poles in its limiting electric
interval. Its upper endpoint is halfway between the last retained
pole and its successor. -/
noncomputable def schwingerClockwiseRealIntegral (b m cutoff ε : ℝ) (N : ℕ) : ℂ :=
  ∫ x in cutoff..((2 * (N : ℝ) + 1) * (Real.pi / (2 * b))),
    schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ)

/-- The same finite cutoff with upper indentations, evaluated before
taking the clockwise electric boundary value. -/
noncomputable def schwingerClockwiseIndentedIntegral (b m cutoff ε r : ℝ) (N : ℕ) : ℂ :=
  let h := Real.pi / (2 * b)
  let K := schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * Complex.I) m
  (∫ x in cutoff..h, K (x : ℂ)) + ∑ n ∈ Finset.range N,
    let p := schwingerProperTimePole b n
    (∫ x in p - h..p - r, K (x : ℂ)) +
      (∫ θ in Real.pi..0,
        ((circleMap (p : ℂ) r θ - (p : ℂ)) * K (circleMap (p : ℂ) r θ)) * Complex.I) +
      (∫ x in p + r..p + h, K (x : ℂ))

private theorem schwinger_magnetic_kernel_differentiableAt (K : ℂ) (m : ℝ) (z : ℂ)
    (hz : 0 < (K * z).re) : DifferentiableAt ℂ (schwingerMagneticProperTimeKernel K m) z := by
  have hz0 : z ≠ 0 := by
    intro h
    simp only [h, mul_zero, Complex.zero_re, lt_self_iff_false] at hz
  have hs : Complex.sinh (K * z) ≠ 0 := by
    intro h
    change (Complex.exp (K * z) - Complex.exp (-(K * z))) / 2 = 0 at h
    have hExp := sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by norm_num))
    have hNorm := congrArg (fun w : ℂ => ‖w‖) hExp
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at hNorm
    linarith only [Real.exp_injective hNorm, hz]
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hDen : (8 : ℂ) * (Real.pi : ℂ) ^ 2 * z ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hp)) (pow_ne_zero _ hz0)
  unfold schwingerMagneticProperTimeKernel
  fun_prop (disch := first | exact hs | exact hDen | norm_num)

set_option maxHeartbeats 400000 in
private theorem schwinger_rotated_primitive (b m ε a C : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (ha : 0 < a) (hC : 0 ≤ C) :
    let K : ℂ := (ε : ℂ) - (b : ℂ) * I
    ∃ P : ℂ → ℂ, ∀ z : ℂ, a ≤ z.re → 0 ≤ z.im → ‖z‖ ≤ C →
      HasDerivAt P (schwingerMagneticProperTimeKernel K m z) z := by
  dsimp only
  let K : ℂ := (ε : ℂ) - (b : ℂ) * I
  let f := schwingerMagneticProperTimeKernel K m
  let d := ε * a
  let B := ‖K‖ * C
  let R := 1 + B ^ 2 / d
  let W := Metric.ball (R : ℂ) R
  let g (w : ℂ) := f (w / K) / K
  have hKr : K.re = ε := by simp [K, Complex.mul_re]
  have hKi : K.im = -b := by simp [K, Complex.mul_im]
  have hK : K ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    rw [hKr, Complex.zero_re] at h'
    exact hε.ne' h'
  have hd : 0 < d := mul_pos hε ha
  have hB : 0 ≤ B := mul_nonneg (norm_nonneg K) hC
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg B) hd.le)
  have hRscale : R * d = d + B ^ 2 := by
    dsimp only [R]
    field_simp [hd.ne'] <;> ring
  have hBound (z : ℂ) (hzr : a ≤ z.re) (hzi : 0 ≤ z.im) (hzC : ‖z‖ ≤ C) : K * z ∈ W := by
    have hWre : d ≤ (K * z).re := by
      rw [Complex.mul_re, hKr, hKi, neg_mul, sub_neg_eq_add]
      exact (mul_le_mul_of_nonneg_left hzr hε.le).trans
        (le_add_of_nonneg_right (mul_nonneg hb.le hzi))
    have hWnorm : ‖K * z‖ ≤ B := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hzC (norm_nonneg K)
    have hSq : ‖K * z‖ ^ 2 ≤ B ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hB).mpr hWnorm
    change dist (K * z) (R : ℂ) < R
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hR.le]
    have hCalc : ‖K * z - (R : ℂ)‖ ^ 2 =
        ‖K * z‖ ^ 2 - 2 * R * (K * z).re + R ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      ring
    rw [hCalc]
    nlinarith only [hSq, hRscale, hd, mul_le_mul_of_nonneg_left hWre hR.le, sq_nonneg B]
  have hRight (w : ℂ) (hw : w ∈ W) : 0 < w.re := by
    have hNorm : ‖w - (R : ℂ)‖ < R := by simpa only [W, Metric.mem_ball, dist_eq_norm] using hw
    have hAbs := (Complex.abs_re_le_norm (w - (R : ℂ))).trans_lt hNorm
    rw [Complex.sub_re, Complex.ofReal_re] at hAbs
    linarith only [(abs_lt.mp hAbs).1]
  have hg : DifferentiableOn ℂ g W := by
    intro w hw
    have hEq : K * (w / K) = w := by field_simp [hK]
    have hPos : 0 < (K * (w / K)).re := hEq.symm ▸ hRight w hw
    have hDiv : DifferentiableAt ℂ (fun z : ℂ => z / K) w :=
      differentiableAt_id.div_const K
    have hOuter : DifferentiableAt ℂ f (w / K) :=
      schwinger_magnetic_kernel_differentiableAt K m (w / K) hPos
    have hComp : DifferentiableAt ℂ (fun z : ℂ => f (z / K)) w :=
      DifferentiableAt.fun_comp' (f := fun z : ℂ => z / K) (g := f) w hOuter hDiv
    exact (hComp.div_const K).differentiableWithinAt
  obtain ⟨F, hF⟩ := hg.isExactOn_ball
  refine ⟨fun z => F (K * z), ?_⟩
  intro z hzr hzi hzC
  have h := (hF (K * z) (hBound z hzr hzi hzC)).comp z ((hasDerivAt_id' z).const_mul K)
  have hEq : (K * z) / K = z := by field_simp [hK]
  simpa only [Function.comp_def, g, hEq, mul_one, div_mul_cancel₀ _ hK] using h

private theorem schwinger_upper_arc_geometry (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (θ : ℝ) (hθ : θ ∈ Set.Icc 0 Real.pi) :
    p - r ≤ (circleMap (p : ℂ) r θ).re ∧
      0 ≤ (circleMap (p : ℂ) r θ).im ∧ ‖circleMap (p : ℂ) r θ‖ ≤ p + r := by
  let z := circleMap (p : ℂ) r θ
  have hNorm : ‖z - (p : ℂ)‖ = r := by
    rw [show z = circleMap (p : ℂ) r θ from rfl, circleMap_sub_center,
      norm_circleMap_zero, abs_of_pos hr]
  have hRe := (abs_le.mp ((Complex.abs_re_le_norm (z - p)).trans_eq hNorm)).1
  rw [Complex.sub_re, Complex.ofReal_re] at hRe
  have hIm : z.im = r * Real.sin θ := by
    have h := congrArg Complex.im (circleMap_sub_center (p : ℂ) r θ)
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero, circleMap_zero_im] at h
    exact h
  refine ⟨by linarith only [hRe], ?_, ?_⟩
  · rw [hIm]
    exact mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  · change ‖z‖ ≤ _
    calc
      _ = ‖(p : ℂ) + (z - p)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖(p : ℂ)‖ + ‖z - p‖ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_of_nonneg hp, hNorm]

/-- The absolutely convergent real-axis proper-time integral at positive
clockwise continuation parameter and positive mass. -/
noncomputable def schwingerClockwiseInfiniteIntegral (b m cutoff ε : ℝ) : ℂ :=
  ∫ x in Set.Ioi cutoff,
    schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ)

/-- Exact clockwise deformation at each positive continuation
parameter, with the upper arcs oriented from left to right. -/
theorem schwinger_clockwise_finite_deformation (b m cutoff ε r : ℝ) (N : ℕ)
    (hb : 0 < b) (hε : 0 < ε) (hCutoff : 0 < cutoff) (hCutoffh : cutoff ≤ Real.pi / (2 * b))
    (hr : 0 < r) (hrh : r < Real.pi / (2 * b)) :
    schwingerClockwiseRealIntegral b m cutoff ε N =
      schwingerClockwiseIndentedIntegral b m cutoff ε r N := by
  let h := Real.pi / (2 * b)
  let K : ℂ := (ε : ℂ) - (b : ℂ) * I
  let f := schwingerMagneticProperTimeKernel K m
  let p (n : ℕ) := schwingerProperTimePole b n
  let q (n : ℕ) := (2 * (n : ℝ) + 1) * h
  have hh : 0 < h := div_pos Real.pi_pos (mul_pos two_pos hb)
  have hP (n : ℕ) : p n = (2 * (n : ℝ) + 2) * h := by
    dsimp only [p, schwingerProperTimePole, h]
    field_simp [hb.ne'] <;> ring
  have hL (n : ℕ) : p n - h = q n := by rw [hP]; dsimp only [q]; ring
  have hR (n : ℕ) : p n + h = q (n + 1) := by
    rw [hP]
    dsimp only [q]
    push_cast
    ring
  have hqMono : Monotone q := by
    intro i j hij
    have hh₁ : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    dsimp only [q]
    gcongr
  have hq0 : q 0 = h := by norm_num [q]
  have hqLow (n : ℕ) : h ≤ q n := hq0 ▸ hqMono (Nat.zero_le n)
  have hC : 0 ≤ q N := (hh.trans_le (hqLow N)).le
  obtain ⟨P, hPderiv⟩ := schwinger_rotated_primitive b m ε cutoff (q N) hb hε hCutoff hC
  have hKr : K.re = ε := by simp [K, Complex.mul_re]
  have hKi : K.im = -b := by simp [K, Complex.mul_im]
  have hHol (z : ℂ) (hzr : cutoff ≤ z.re) (hzi : 0 ≤ z.im) : DifferentiableAt ℂ f z := by
    apply schwinger_magnetic_kernel_differentiableAt
    rw [Complex.mul_re, hKr, hKi, neg_mul, sub_neg_eq_add]
    exact add_pos_of_pos_of_nonneg (mul_pos hε (hCutoff.trans_le hzr)) (mul_nonneg hb.le hzi)
  have hReal (x y : ℝ) (hx : cutoff ≤ x) (hxy : x ≤ y) (hy : y ≤ q N) :
      (∫ t in x..y, f (t : ℂ)) = P (y : ℂ) - P (x : ℂ) := by
    have hAt (t : ℝ) (ht : t ∈ Set.uIcc x y) : cutoff ≤ t ∧ t ≤ q N := by
      rw [Set.uIcc_of_le hxy] at ht
      exact ⟨hx.trans ht.1, ht.2.trans hy⟩
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => P (t : ℂ))
    · intro t ht
      have ht0 := hCutoff.trans_le (hAt t ht).1
      have h := hPderiv (t : ℂ) (by simpa only [Complex.ofReal_re] using (hAt t ht).1)
        (by simp) (by simpa only [Complex.norm_of_nonneg ht0.le] using (hAt t ht).2)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul, Function.comp_def] using
        h.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))
    · apply ContinuousOn.intervalIntegrable
      intro t ht
      have h : DifferentiableAt ℂ f (t : ℂ) :=
        hHol (t : ℂ) (by simpa only [Complex.ofReal_re] using (hAt t ht).1) (by simp)
      exact (h.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hArc (n : ℕ) (hn : n < N) :
      (∫ θ in Real.pi..0,
        ((circleMap (p n : ℂ) r θ - (p n : ℂ)) * f (circleMap (p n : ℂ) r θ)) * I) =
        P ((p n + r : ℝ) : ℂ) - P ((p n - r : ℝ) : ℂ) := by
    let Z (θ : ℝ) := circleMap (p n : ℂ) r θ
    have hp : 0 ≤ p n := by rw [hP]; positivity
    have hSeg (θ : ℝ) (hθ : θ ∈ Set.uIcc Real.pi 0) :
        cutoff ≤ (Z θ).re ∧ 0 ≤ (Z θ).im ∧ ‖Z θ‖ ≤ q N := by
      rw [Set.uIcc_of_ge Real.pi_pos.le] at hθ
      obtain ⟨hl, hi, hu⟩ := schwinger_upper_arc_geometry (p n) r hp hr θ hθ
      have h₁ : cutoff ≤ p n - h := by rw [hL]; exact hCutoffh.trans (hqLow n)
      have h₂ : p n + h ≤ q N := by rw [hR]; exact hqMono (Nat.succ_le_of_lt hn)
      refine ⟨?_, hi, ?_⟩
      · exact (h₁.trans (sub_le_sub_left hrh.le _)).trans hl
      · exact (hu.trans (add_le_add_right hrh.le _)).trans h₂
    have hFTC : (∫ θ in Real.pi..0, ((Z θ - (p n : ℂ)) * f (Z θ)) * I) =
        P (Z 0) - P (Z Real.pi) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => P (Z θ))
      · intro θ hθ
        have hh := hSeg θ hθ
        have h := (hPderiv (Z θ) hh.1 hh.2.1 hh.2.2).scomp θ
          (hasDerivAt_circleMap (p n : ℂ) r θ)
        rw [show Z θ - (p n : ℂ) = circleMap 0 r θ from circleMap_sub_center _ _ _]
        exact h.congr_deriv (by simp only [smul_eq_mul]; ring)
      · apply ContinuousOn.intervalIntegrable
        intro θ hθ
        have hh := hSeg θ hθ
        have hZ : ContinuousAt Z θ := (continuous_circleMap (p n : ℂ) r).continuousAt
        exact (((hZ.sub continuousAt_const).mul
          ((hHol (Z θ) hh.1 hh.2.1).continuousAt.comp hZ)).mul continuousAt_const).continuousWithinAt
    have hZero : Z 0 = ((p n + r : ℝ) : ℂ) := by simp [Z, circleMap]
    have hPi : Z Real.pi = ((p n - r : ℝ) : ℂ) := by
      simp [Z, circleMap, Complex.exp_pi_mul_I, sub_eq_add_neg]
    rw [hZero, hPi] at hFTC
    exact hFTC
  have hBlock (n : ℕ) (hn : n < N) :
      (∫ t in p n - h..p n - r, f (t : ℂ)) +
        (∫ θ in Real.pi..0,
          ((circleMap (p n : ℂ) r θ - (p n : ℂ)) * f (circleMap (p n : ℂ) r θ)) * I) +
        (∫ t in p n + r..p n + h, f (t : ℂ)) =
        P (q (n + 1) : ℝ) - P (q n : ℝ) := by
    have hlo : cutoff ≤ p n - h := by rw [hL]; exact hCutoffh.trans (hqLow n)
    have hhi : p n + h ≤ q N := by rw [hR]; exact hqMono (Nat.succ_le_of_lt hn)
    have hLR : p n - h ≤ p n - r := sub_le_sub_left hrh.le _
    have hRL : p n + r ≤ p n + h := add_le_add_right hrh.le _
    have hmid : p n - r ≤ p n + r := by linarith only [hr]
    rw [hReal _ _ hlo hLR (hmid.trans (hRL.trans hhi)), hArc n hn,
      hReal _ _ (hlo.trans (hLR.trans hmid)) hRL hhi, hL, hR]
    abel
  have hTel (k : ℕ) :
      (∑ n ∈ Finset.range k, (P (q (n + 1) : ℝ) - P (q n : ℝ))) =
        P (q k : ℝ) - P (q 0 : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; abel
  have hEq :
      (∫ t in cutoff..h, f (t : ℂ)) + (∑ n ∈ Finset.range N,
        ((∫ t in p n - h..p n - r, f (t : ℂ)) +
        (∫ θ in Real.pi..0,
          ((circleMap (p n : ℂ) r θ - (p n : ℂ)) * f (circleMap (p n : ℂ) r θ)) * I) +
        (∫ t in p n + r..p n + h, f (t : ℂ)))) =
        P (q N : ℝ) - P (cutoff : ℝ) := by
    rw [hReal _ _ le_rfl hCutoffh (hqLow N)]
    rw [Finset.sum_congr rfl (fun n hn => hBlock n (Finset.mem_range.mp hn)), hTel, hq0]
    abel
  exact (hReal _ _ le_rfl (hCutoffh.trans (hqLow N)) le_rfl).trans hEq.symm

private theorem schwinger_parameterized_interval_integral_limit (a d : ℝ)
    (F : ℝ → ℝ → ℂ) (hMeas : ∀ ε, Measurable (F ε))
    (hContinuous : ∀ t ∈ Set.uIcc a d, ContinuousAt (Function.uncurry F) (0, t)) :
    Tendsto (fun ε => ∫ t in a..d, F ε t) (𝓝[>] 0)
      (𝓝 (∫ t in a..d, F 0 t)) := by
  have hF0 (t : ℝ) (ht : t ∈ Set.uIcc a d) : ContinuousAt (F 0) t :=
    (hContinuous t ht).comp (continuousAt_const.prodMk continuousAt_id)
  have hNear : ∀ᶠ ε : ℝ in 𝓝 0, ∀ t ∈ Set.uIcc a d, ‖F ε t - F 0 t‖ < 1 := by
    apply isCompact_uIcc.eventually_forall_of_forall_eventually
    intro t ht
    have h : Tendsto (fun v : ℝ × ℝ => ‖F v.1 v.2 - F 0 v.2‖) (𝓝 (0, t)) (𝓝 0) := by
      have h' := (hContinuous t ht).sub ((hF0 t ht).comp continuousAt_snd)
      have ht' := h'.norm.tendsto
      change Tendsto (fun v : ℝ × ℝ => ‖F v.1 v.2 - F 0 v.2‖) (𝓝 (0, t))
        (𝓝 ‖F 0 t - F 0 t‖) at ht'
      rwa [sub_self, norm_zero] at ht'
    exact h.eventually_lt_const zero_lt_one
  have hF0On : ContinuousOn (F 0) (Set.uIcc a d) :=
    fun t ht => (hF0 t ht).continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_uIcc.bddAbove_image hF0On.norm
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B + 1)
  · exact Eventually.of_forall fun ε => (hMeas ε).aestronglyMeasurable
  · filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with ε hε
    exact ae_of_all _ fun t ht => by
      have ht' := uIoc_subset_uIcc ht
      have hBt : ‖F 0 t‖ ≤ B := hB ⟨t, ht', rfl⟩
      have hEt := (hε t ht').le
      calc
        ‖F ε t‖ = ‖F 0 t + (F ε t - F 0 t)‖ := by rw [add_comm (F 0 t), sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add hBt hEt)
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun t ht => ?_
    have hPath : ContinuousAt (fun ε : ℝ => (ε, t)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hAt : ContinuousAt (fun ε : ℝ => F ε t) 0 :=
      ContinuousAt.comp' (f := fun ε : ℝ => (ε, t)) (hContinuous t (uIoc_subset_uIcc ht)) hPath
    exact hAt.tendsto.mono_left nhdsWithin_le_nhds

private theorem schwinger_clockwise_path_integral_limit (b m a d : ℝ)
    (γ w : ℝ → ℂ) (hγ : Continuous γ) (hw : Continuous w)
    (hSafe : ∀ t ∈ Set.uIcc a d, Complex.sin ((b : ℂ) * γ t) ≠ 0) :
    Tendsto (fun ε : ℝ => ∫ t in a..d,
      schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * I) m (γ t) * w t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in a..d, schwingerProperTimeKernel b m (γ t) * w t)) := by
  let K (ε : ℝ) := (ε : ℂ) - (b : ℂ) * I
  let F (ε t : ℝ) := schwingerMagneticProperTimeKernel (K ε) m (γ t) * w t
  have hK0 : K 0 = -(b : ℂ) * I := by
    simp only [K, Complex.ofReal_zero, zero_sub, neg_mul]
  have hContinuous (t : ℝ) (ht : t ∈ Set.uIcc a d) :
      ContinuousAt (Function.uncurry F) (0, t) := by
    let z (v : ℝ × ℝ) := γ v.2
    let A (v : ℝ × ℝ) := K v.1 * z v
    have hz : Continuous z := hγ.comp continuous_snd
    have hA : Continuous A := ((Complex.continuous_ofReal.sub continuous_const).comp continuous_fst).mul hz
    have hz0 : z (0, t) ≠ 0 := by
      intro h
      exact hSafe t ht (by simpa only [z, h, mul_zero, Complex.sin_zero])
    have hA0 : Complex.sinh (A (0, t)) ≠ 0 := by
      change Complex.sinh (K 0 * γ t) ≠ 0
      rw [hK0, show -(b : ℂ) * I * γ t = -(((b : ℂ) * γ t) * I) by ring,
        Complex.sinh_neg, Complex.sinh_mul_I]
      exact neg_ne_zero.mpr (mul_ne_zero (hSafe t ht) I_ne_zero)
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hDen0 : (8 * (Real.pi : ℂ) ^ 2) * z (0, t) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hπ)) (pow_ne_zero _ hz0)
    have hPref : ContinuousAt (fun v : ℝ × ℝ =>
        -(Complex.exp (-(m : ℂ) ^ 2 * z v) / (8 * (Real.pi : ℂ) ^ 2 * z v ^ 3))) (0, t) :=
      (((Complex.continuous_exp.comp (continuous_const.mul hz)).continuousAt.div
        ((continuous_const.mul (hz.pow 3)).continuousAt) hDen0)).neg
    have hCore : ContinuousAt (fun v : ℝ × ℝ => A v * Complex.cosh (A v) /
        Complex.sinh (A v) - 1 - (A v) ^ 2 / 3) (0, t) :=
      ((((hA.mul (Complex.continuous_cosh.comp hA)).continuousAt.div
        (Complex.continuous_sinh.comp hA).continuousAt hA0).sub continuousAt_const).sub
        ((hA.pow 2).div_const 3).continuousAt)
    exact (hPref.mul hCore).mul (hw.comp continuous_snd).continuousAt
  have hMeas (ε : ℝ) : Measurable (F ε) := by
    have hA : Measurable (fun t => K ε * γ t) := measurable_const.mul hγ.measurable
    have hDen : Measurable (fun t => 8 * (Real.pi : ℂ) ^ 2 * (γ t) ^ 3) :=
      measurable_const.mul (hγ.measurable.pow_const _)
    have hNum : Measurable (fun t => Complex.exp (-(m : ℂ) ^ 2 * γ t)) :=
      Complex.continuous_exp.measurable.comp (measurable_const.mul hγ.measurable)
    have hRatio := (hA.mul (Complex.continuous_cosh.measurable.comp hA)).div
      (Complex.continuous_sinh.measurable.comp hA)
    exact (((hNum.div hDen).neg).mul ((hRatio.sub measurable_const).sub
      ((hA.pow_const (2 : ℕ)).div measurable_const))).mul hw.measurable
  have hDom := schwinger_parameterized_interval_integral_limit a d F hMeas hContinuous
  have hBoundary : (∫ t in a..d, F 0 t) =
      ∫ t in a..d, schwingerProperTimeKernel b m (γ t) * w t := by
    simp only [F, hK0, schwinger_magnetic_proper_time_rotate]
  rw [hBoundary] at hDom
  exact hDom

private theorem schwinger_electric_cell_sine_ne_zero (b : ℝ) (hb : 0 < b) (n : ℕ)
    (z : ℂ) (hlo : schwingerProperTimePole b n - Real.pi / (2 * b) ≤ z.re)
    (hhi : z.re ≤ schwingerProperTimePole b n + Real.pi / (2 * b))
    (hz : z ≠ (schwingerProperTimePole b n : ℝ)) :
    Complex.sin ((b : ℂ) * z) ≠ 0 := by
  intro he
  obtain ⟨j, hj⟩ := Complex.sin_eq_zero_iff.mp he
  rw [← Complex.ofReal_intCast] at hj
  have hRe : b * z.re = (j : ℝ) * Real.pi := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero] using congrArg Complex.re hj
  have hIm : b * z.im = 0 := by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, add_zero] using congrArg Complex.im hj
  have hP : b * schwingerProperTimePole b n = (n + 1 : ℝ) * Real.pi := by
    dsimp only [schwingerProperTimePole]
    field_simp [hb.ne'] <;> ring
  have hH : b * (Real.pi / (2 * b)) = Real.pi / 2 := by field_simp [hb.ne'] <;> ring
  have hLo := mul_le_mul_of_nonneg_left hlo hb.le
  have hHi := mul_le_mul_of_nonneg_left hhi hb.le
  rw [mul_sub, hP, hH, hRe] at hLo
  rw [mul_add, hP, hH, hRe] at hHi
  have h₁ : (n : ℝ) < (j : ℝ) := (mul_lt_mul_iff_left₀ Real.pi_pos).mp (by
    nlinarith only [hLo, Real.pi_pos])
  have h₂ : (j : ℝ) < (n : ℝ) + 2 := (mul_lt_mul_iff_left₀ Real.pi_pos).mp (by
    nlinarith only [hHi, Real.pi_pos])
  have hj₁ : (n : ℤ) < j := by exact_mod_cast h₁
  have hj₂ : j < (n : ℤ) + 2 := by exact_mod_cast h₂
  have hjEq : j = (n : ℤ) + 1 := by omega
  have hEqR : z.re = schwingerProperTimePole b n := by
    rw [hjEq, Int.cast_add, Int.cast_natCast, Int.cast_one, ← hP] at hRe
    exact mul_left_cancel₀ hb.ne' hRe
  exact hz (Complex.ext (by simpa using hEqR)
    (by simpa using (mul_eq_zero.mp hIm).resolve_left hb.ne'))

/-- The finite rotated real integral tends to the actual causal contour
at fixed nonzero indentation radius. -/
theorem schwinger_clockwise_finite_boundary (b m cutoff r : ℝ) (N : ℕ)
    (hb : 0 < b) (hCutoff : 0 < cutoff) (hCutoffh : cutoff ≤ Real.pi / (2 * b))
    (hr : 0 < r) (hrh : r < Real.pi / (2 * b)) :
    Tendsto (fun ε => schwingerClockwiseRealIntegral b m cutoff ε N) (𝓝[>] (0 : ℝ))
      (𝓝 (schwingerProperTimeContour b m cutoff r N)) := by
  let h := Real.pi / (2 * b)
  let K (ε : ℝ) := (ε : ℂ) - (b : ℂ) * I
  let f (ε : ℝ) := schwingerMagneticProperTimeKernel (K ε) m
  let g := schwingerProperTimeKernel b m
  let p (n : ℕ) := schwingerProperTimePole b n
  have hh : 0 < h := div_pos Real.pi_pos (mul_pos two_pos hb)
  have hBh : b * h = Real.pi / 2 := by dsimp only [h]; field_simp [hb.ne'] <;> ring
  have hLine (a d : ℝ)
      (hSafe : ∀ t ∈ Set.uIcc a d, Complex.sin ((b : ℂ) * (t : ℂ)) ≠ 0) :
      Tendsto (fun ε => ∫ t in a..d, f ε (t : ℂ)) (𝓝[>] 0)
        (𝓝 (∫ t in a..d, g (t : ℂ))) := by
    simpa only [mul_one, f, K, g] using
      schwinger_clockwise_path_integral_limit b m a d ((↑) : ℝ → ℂ) (fun _ => 1)
        Complex.continuous_ofReal continuous_const hSafe
  have hFirst : Tendsto (fun ε => ∫ t in cutoff..h, f ε (t : ℂ)) (𝓝[>] 0)
      (𝓝 (∫ t in cutoff..h, g (t : ℂ))) := by
    apply hLine
    intro t ht
    rw [Set.uIcc_of_le hCutoffh] at ht
    have hPos : 0 < b * t := mul_pos hb (hCutoff.trans_le ht.1)
    have hLe : b * t ≤ Real.pi / 2 := by
      rw [← hBh]
      exact mul_le_mul_of_nonneg_left ht.2 hb.le
    have hlt : b * t < Real.pi := hLe.trans_lt (by linarith [Real.pi_pos])
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi hPos hlt).ne'
  have hCell (n : ℕ) :
      Tendsto (fun ε => (∫ t in p n - h..p n - r, f ε (t : ℂ)) +
        (∫ θ in Real.pi..0, ((circleMap (p n : ℂ) r θ - (p n : ℂ)) *
          f ε (circleMap (p n : ℂ) r θ)) * I) +
        (∫ t in p n + r..p n + h, f ε (t : ℂ))) (𝓝[>] 0)
        (𝓝 ((∫ t in p n - h..p n - r, g (t : ℂ)) +
          (∫ θ in Real.pi..0, ((circleMap (p n : ℂ) r θ - (p n : ℂ)) *
            g (circleMap (p n : ℂ) r θ)) * I) +
          (∫ t in p n + r..p n + h, g (t : ℂ)))) := by
    have hLeft : Tendsto (fun ε => ∫ t in p n - h..p n - r, f ε (t : ℂ)) (𝓝[>] 0)
        (𝓝 (∫ t in p n - h..p n - r, g (t : ℂ))) := by
      apply hLine
      intro t ht
      rw [Set.uIcc_of_le (sub_le_sub_left hrh.le _)] at ht
      have hlt : t < p n := ht.2.trans_lt (sub_lt_self _ hr)
      refine schwinger_electric_cell_sine_ne_zero b hb n (t : ℂ) ht.1
        (by simpa only [Complex.ofReal_re] using hlt.le.trans (le_add_of_nonneg_right hh.le)) ?_
      intro he
      exact hlt.ne (Complex.ofReal_injective he)
    have hRight : Tendsto (fun ε => ∫ t in p n + r..p n + h, f ε (t : ℂ)) (𝓝[>] 0)
        (𝓝 (∫ t in p n + r..p n + h, g (t : ℂ))) := by
      apply hLine
      intro t ht
      rw [Set.uIcc_of_le (add_le_add_right hrh.le _)] at ht
      have hlt : p n < t := (lt_add_of_pos_right _ hr).trans_le ht.1
      refine schwinger_electric_cell_sine_ne_zero b hb n (t : ℂ)
        (by simpa only [Complex.ofReal_re] using (sub_le_self (p n) hh.le).trans hlt.le) ht.2 ?_
      intro he
      exact hlt.ne' (Complex.ofReal_injective he)
    let γ := circleMap (p n : ℂ) r
    let w (θ : ℝ) := (γ θ - (p n : ℂ)) * I
    have hγ := continuous_circleMap (p n : ℂ) r
    have hw : Continuous w := (hγ.sub continuous_const).mul continuous_const
    have hSafe (θ : ℝ) (_ : θ ∈ Set.uIcc Real.pi 0) : Complex.sin ((b : ℂ) * γ θ) ≠ 0 := by
      have hDist : ‖γ θ - (p n : ℂ)‖ = r := by
        dsimp only [γ]
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
      have hR := Complex.abs_re_le_norm (γ θ - (p n : ℂ))
      rw [hDist, Complex.sub_re, Complex.ofReal_re] at hR
      obtain ⟨hlo, hhi⟩ := abs_le.mp hR
      apply schwinger_electric_cell_sine_ne_zero b hb n
      · change p n - h ≤ _
        linarith only [hlo, hrh]
      · change _ ≤ p n + h
        linarith only [hhi, hrh]
      · intro h
        rw [h, sub_self, norm_zero] at hDist
        exact hr.ne' hDist.symm
    have hArc := schwinger_clockwise_path_integral_limit b m Real.pi 0 γ w hγ hw hSafe
    have hMove (j : ℂ → ℂ) (θ : ℝ) :
        j (γ θ) * w θ = ((γ θ - (p n : ℂ)) * j (γ θ)) * I := by
      dsimp only [w]
      ring
    simp_rw [hMove] at hArc
    exact (hLeft.add hArc).add hRight
  have hIndented : Tendsto (fun ε => schwingerClockwiseIndentedIntegral b m cutoff ε r N)
      (𝓝[>] 0) (𝓝 (schwingerProperTimeContour b m cutoff r N)) :=
    hFirst.add (tendsto_finsetSum (Finset.range N) (fun n _ => hCell n))
  refine hIndented.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with ε hε
  exact (schwinger_clockwise_finite_deformation b m cutoff ε r N hb hε hCutoff hCutoffh hr hrh).symm

/-- Taking the clockwise boundary before removing the pole-count cutoff
gives twice the causal imaginary density with the existing normalization. -/
theorem schwinger_clockwise_ordered_decay (b m cutoff : ℝ) (hb : 0 < b)
    (hCutoff : 0 < cutoff) (hCutoffh : cutoff ≤ Real.pi / (2 * b)) :
    Tendsto (fun N : ℕ => limUnder (𝓝[>] (0 : ℝ))
      (fun ε => 2 * (schwingerClockwiseRealIntegral b m cutoff ε N).im))
      atTop (𝓝 (schwingerCausalProperTimeDecay b m cutoff)) := by
  let h := Real.pi / (2 * b)
  let D (N : ℕ) := limUnder (𝓝[>] (0 : ℝ))
    (fun ε => 2 * (schwingerClockwiseRealIntegral b m cutoff ε N).im)
  have hh : 0 < h := div_pos Real.pi_pos (mul_pos two_pos hb)
  have hFixed (N : ℕ) (r : ℝ) (hr : 0 < r) (hrh : r < h) :
      D N = 2 * (schwingerProperTimeContour b m cutoff r N).im := by
    have h := (Complex.continuous_im.tendsto _).comp
      (schwinger_clockwise_finite_boundary b m cutoff r N hb hCutoff hCutoffh hr hrh)
    exact (h.const_mul 2).limUnder_eq
  have hInner (N : ℕ) : limUnder (𝓝[>] (0 : ℝ))
      (fun r => 2 * (schwingerProperTimeContour b m cutoff r N).im) = D N := by
    have hEv : ∀ᶠ r : ℝ in 𝓝[>] 0, 2 * (schwingerProperTimeContour b m cutoff r N).im = D N := by
      have hSmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < h := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh)
      filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hSmall] with r hr hrh
      exact (hFixed N r hr hrh).symm
    have hT : Tendsto (fun r => 2 * (schwingerProperTimeContour b m cutoff r N).im)
        (𝓝[>] (0 : ℝ)) (𝓝 (D N)) :=
      (tendsto_const_nhds (x := D N)).congr' (Filter.EventuallyEq.symm hEv)
    exact hT.limUnder_eq
  exact (schwinger_causal_proper_time_decay b m cutoff hb).1.congr hInner

private def schwingerClockwiseField (b ε : ℝ) : ℂ := (ε : ℂ) - (b : ℂ) * I

private def schwingerRaisedPoint (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I

private theorem schwinger_raised_point_re (x y : ℝ) : (schwingerRaisedPoint x y).re = x := by
  simp [schwingerRaisedPoint, Complex.mul_re]

private theorem schwinger_raised_field_re (b ε x y : ℝ) :
    (schwingerClockwiseField b ε * schwingerRaisedPoint x y).re = ε * x + b * y := by
  simp [schwingerClockwiseField, schwingerRaisedPoint, Complex.mul_re, Complex.mul_im]

private theorem schwinger_exp_den_bound (w : ℂ) (a : ℝ) (ha : a ≤ w.re) :
    1 - Real.exp (-2 * a) ≤ ‖1 - Complex.exp (-2 * w)‖ := by
  have hE : ‖Complex.exp (-2 * w)‖ ≤ Real.exp (-2 * a) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hn : ((-2 : ℂ) * w).re = -2 * w.re := by norm_num [Complex.mul_re]
    rw [hn]
    linarith only [ha]
  calc
    _ ≤ 1 - ‖Complex.exp (-2 * w)‖ := sub_le_sub_left hE _
    _ ≤ _ := by simpa using (norm_sub_norm_le (1 : ℂ) (Complex.exp (-2 * w)))

private theorem schwinger_kernel_prefactor_norm (m : ℝ) (z : ℂ) :
    ‖-(Complex.exp (-(m : ℂ) ^ 2 * z) / (8 * (Real.pi : ℂ) ^ 2 * z ^ 3))‖ =
      Real.exp (-m ^ 2 * z.re) / (8 * Real.pi ^ 2 * ‖z‖ ^ 3) := by
  have hMass : -(m : ℂ) ^ 2 = ((-m ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_pow]
  have hRe : (-(m : ℂ) ^ 2 * z).re = -m ^ 2 * z.re := by
    rw [hMass, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hEight : ‖(8 : ℂ)‖ = (8 : ℝ) := Complex.norm_natCast 8
  rw [norm_neg, norm_div, norm_exp, hRe, norm_mul, norm_mul, norm_pow, norm_pow,
    hEight, Complex.norm_of_nonneg Real.pi_pos.le]

private theorem schwinger_norm_sub_sub_le (a b d : ℂ) (A B D : ℝ)
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hd : ‖d‖ ≤ D) :
    ‖a - b - d‖ ≤ A + B + D := by
  have h₁ := norm_sub_le (a - b) d
  have h₂ := norm_sub_le a b
  linarith only [h₁, h₂, ha, hb, hd]

set_option maxHeartbeats 400000 in
private theorem schwinger_kernel_exponential_bound (K z : ℂ) (m d A c : ℝ)
    (hd : 0 < d) (hz : d ≤ z.re) (hA : ‖K‖ ≤ A)
    (hc : 0 < c) (hDen : c ≤ ‖1 - Complex.exp (-2 * (K * z))‖)
    (hPos : 0 ≤ (K * z).re) :
    ‖schwingerMagneticProperTimeKernel K m z‖ ≤
      ((A * (2 / c) / d ^ 2 + 1 / d ^ 3 + A ^ 2 / (3 * d)) /
        (8 * Real.pi ^ 2)) * Real.exp (-m ^ 2 * z.re) := by
  let w := K * z
  let q := Complex.exp (-2 * w)
  have hq : ‖q‖ ≤ 1 := by
    apply le_trans _ (le_of_eq Real.exp_zero)
    rw [show ‖q‖ = Real.exp (-2 * w.re) by
      unfold q; rw [Complex.norm_exp]; congr 1; norm_num [Complex.mul_re] ]
    exact Real.exp_le_exp.mpr (by linarith only [hPos])
  have hD : Complex.cosh w / Complex.sinh w = (1 + q) / (1 - q) := by
    have hq' : q = Complex.exp (-w) / Complex.exp w := by
      change Complex.exp (-2 * w) = Complex.exp (-w) / Complex.exp w
      rw [show -2 * w = -w + -w by ring, Complex.exp_add, div_eq_mul_inv]
      rw [Complex.exp_neg] <;> ring
    have hExp := Complex.exp_ne_zero w
    have hAdd : 1 + Complex.exp (-w) / Complex.exp w =
        (Complex.exp w + Complex.exp (-w)) / Complex.exp w := by
      rw [add_div, div_self hExp]
    have hSub : 1 - Complex.exp (-w) / Complex.exp w =
        (Complex.exp w - Complex.exp (-w)) / Complex.exp w := by
      rw [sub_div, div_self hExp]
    unfold Complex.cosh Complex.sinh
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℂ) ≠ 0), hq', hAdd, hSub,
      div_div_div_cancel_right₀ hExp]
  have hRatio : ‖Complex.cosh w / Complex.sinh w‖ ≤ 2 / c := by
    rw [hD, norm_div]
    apply div_le_div₀ (by norm_num) _ hc hDen
    exact (norm_add_le _ _).trans (by rw [norm_one]; linarith only [hq])
  let E := Real.exp (-m ^ 2 * z.re)
  let Z := ‖z‖
  have hZ : d ≤ Z := hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm z))
  have hZpos : 0 < Z := hd.trans_le hZ
  have hA0 : 0 ≤ A := (norm_nonneg K).trans hA
  have hInside :
      ‖w * Complex.cosh w / Complex.sinh w - 1 - w ^ 2 / 3‖ ≤
        A * Z * (2 / c) + 1 + (A * Z) ^ 2 / 3 := by
    have hw : ‖w‖ ≤ A * Z := by
      dsimp only [w, Z]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    have hFirst : ‖w * Complex.cosh w / Complex.sinh w‖ ≤ A * Z * (2 / c) := by
      rw [mul_div_assoc, norm_mul]
      exact mul_le_mul hw hRatio (norm_nonneg _) (mul_nonneg hA0 hZpos.le)
    have hLast : ‖w ^ 2 / 3‖ ≤ (A * Z) ^ 2 / 3 := by
      rw [norm_div, norm_pow]
      have hThree : ‖(3 : ℂ)‖ = 3 := by norm_num
      rw [hThree]
      exact div_le_div_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA0 hZpos.le)).mpr hw) (by norm_num)
    exact schwinger_norm_sub_sub_le _ 1 _ _ 1 _ hFirst (le_of_eq norm_one) hLast
  have hPref : ‖-(Complex.exp (-(m : ℂ) ^ 2 * z) / (8 * (Real.pi : ℂ) ^ 2 * z ^ 3))‖ =
      E / (8 * Real.pi ^ 2 * Z ^ 3) :=
    schwinger_kernel_prefactor_norm m z
  unfold schwingerMagneticProperTimeKernel
  rw [norm_mul, hPref]
  calc
    _ ≤ E / (8 * Real.pi ^ 2 * Z ^ 3) *
        (A * Z * (2 / c) + 1 + (A * Z) ^ 2 / 3) :=
      mul_le_mul_of_nonneg_left hInside (by dsimp only [E]; positivity)
    _ = ((A * (2 / c) / Z ^ 2 + 1 / Z ^ 3 + A ^ 2 / (3 * Z)) /
        (8 * Real.pi ^ 2)) * E := by
      field_simp [hZpos.ne', Real.pi_ne_zero, hc.ne'] <;> ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp only [E]; positivity)
      apply div_le_div_of_nonneg_right _ (by positivity)
      gcongr

private theorem schwinger_kernel_path_measurable (K : ℂ) (m : ℝ)
    (z : ℝ → ℂ) (hz : Continuous z) :
    Measurable (fun t => schwingerMagneticProperTimeKernel K m (z t)) := by
  unfold schwingerMagneticProperTimeKernel
  fun_prop

private theorem schwinger_kernel_on_ray_integrable (K : ℂ) (m cutoff y A c : ℝ)
    (hm : 0 < m) (hCutoff : 0 < cutoff) (hA : ‖K‖ ≤ A) (hc : 0 < c)
    (hSafe : ∀ x ≥ cutoff, 0 ≤ (K * schwingerRaisedPoint x y).re ∧
      c ≤ ‖1 - Complex.exp (-2 * (K * schwingerRaisedPoint x y))‖) :
    IntegrableOn (fun x => schwingerMagneticProperTimeKernel K m (schwingerRaisedPoint x y))
      (Set.Ioi cutoff) := by
  let C := (A * (2 / c) / cutoff ^ 2 + 1 / cutoff ^ 3 + A ^ 2 / (3 * cutoff)) / (8 * Real.pi ^ 2)
  have hExp := (exp_neg_integrableOn_Ioi cutoff (pow_pos hm 2)).const_mul C
  apply hExp.mono'
  · have hPath : Continuous (fun x => schwingerRaisedPoint x y) := by
      unfold schwingerRaisedPoint
      fun_prop
    exact (schwinger_kernel_path_measurable K m _ hPath).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
    have hx' := (show cutoff < x from hx).le
    have h := schwinger_kernel_exponential_bound K (schwingerRaisedPoint x y) m cutoff A c hCutoff
      (by simpa only [schwinger_raised_point_re] using hx')
      hA hc (hSafe x hx').2 (hSafe x hx').1
    simpa only [C, schwinger_raised_point_re] using h

/-- At every positive clockwise parameter the real proper-time kernel is
absolutely integrable above the positive lower cutoff. -/
theorem schwinger_clockwise_real_integrable (b m cutoff ε : ℝ) (hm : 0 < m)
    (hCutoff : 0 < cutoff) (hε : 0 < ε) :
    IntegrableOn (fun x : ℝ =>
      schwingerMagneticProperTimeKernel ((ε : ℂ) - (b : ℂ) * Complex.I) m (x : ℂ))
      (Set.Ioi cutoff) := by
  let K := schwingerClockwiseField b ε
  have hd : 0 < ε * cutoff := mul_pos hε hCutoff
  let c := 1 - Real.exp (-2 * (ε * cutoff))
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hd]))
  have hBound (x : ℝ) (hx : cutoff ≤ x) : ε * cutoff ≤ (K * schwingerRaisedPoint x 0).re := by
    rw [schwinger_raised_field_re, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left hx hε.le
  have h := schwinger_kernel_on_ray_integrable K m cutoff 0 ‖K‖ c hm hCutoff le_rfl hc
    (fun x hx => ⟨hd.le.trans (hBound x hx), schwinger_exp_den_bound _ _ (hBound x hx)⟩)
  simpa only [K, schwingerClockwiseField, schwingerRaisedPoint, Complex.ofReal_zero,
    zero_mul, add_zero] using h

set_option maxHeartbeats 400000 in
private theorem schwinger_rectangle_deformation (b m cutoff q ε r : ℝ)
    (hb : 0 < b) (hε : 0 < ε) (hCutoff : 0 < cutoff) (hq : cutoff ≤ q) (hr : 0 < r) :
    let f := schwingerMagneticProperTimeKernel (schwingerClockwiseField b ε) m
    (∫ x in cutoff..q, f (x : ℂ)) =
      (∫ y in 0..r, f (schwingerRaisedPoint cutoff y) * I) +
        (∫ x in cutoff..q, f (schwingerRaisedPoint x r)) -
          (∫ y in 0..r, f (schwingerRaisedPoint q y) * I) := by
  dsimp only
  let K := schwingerClockwiseField b ε
  let f := schwingerMagneticProperTimeKernel K m
  obtain ⟨P, hP⟩ := schwinger_rotated_primitive b m ε cutoff (q + r) hb hε hCutoff
    (add_nonneg (hCutoff.le.trans hq) hr.le)
  have hDeriv (x y : ℝ) (hx : x ∈ Set.Icc cutoff q) (hy : y ∈ Set.Icc 0 r) :
      HasDerivAt P (f (schwingerRaisedPoint x y)) (schwingerRaisedPoint x y) := by
    apply hP
    · simpa only [schwinger_raised_point_re] using hx.1
    · simpa [schwingerRaisedPoint, Complex.mul_im] using hy.1
    · calc
        ‖schwingerRaisedPoint x y‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = x + y := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg (hCutoff.le.trans hx.1),
            Complex.norm_of_nonneg hy.1]
        _ ≤ q + r := add_le_add hx.2 hy.2
  have hCont (x y : ℝ) (hx : x ∈ Set.Icc cutoff q) (hy : y ∈ Set.Icc 0 r) :
      ContinuousAt f (schwingerRaisedPoint x y) := by
    apply (schwinger_magnetic_kernel_differentiableAt _ _ _ ?_).continuousAt
    rw [schwinger_raised_field_re]
    exact add_pos_of_pos_of_nonneg (mul_pos hε (hCutoff.trans_le hx.1)) (mul_nonneg hb.le hy.1)
  have hHoriz (y : ℝ) (hy : y ∈ Set.Icc 0 r) :
      (∫ x in cutoff..q, f (schwingerRaisedPoint x y)) =
        P (schwingerRaisedPoint q y) - P (schwingerRaisedPoint cutoff y) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => P (schwingerRaisedPoint x y))
    · intro x hx
      rw [Set.uIcc_of_le hq] at hx
      have hPath : HasDerivAt (fun t => schwingerRaisedPoint t y) 1 x :=
        (Complex.ofRealCLM.hasDerivAt (x := x)).add_const _
      simpa only [one_smul, Function.comp_def] using (hDeriv x y hx hy).scomp x hPath
    · apply ContinuousOn.intervalIntegrable
      intro x hx
      rw [Set.uIcc_of_le hq] at hx
      have hPath : Continuous (fun t => schwingerRaisedPoint t y) := by
        unfold schwingerRaisedPoint
        fun_prop
      have hAt : ContinuousAt (fun t => f (schwingerRaisedPoint t y)) x :=
        ContinuousAt.comp' (f := fun t => schwingerRaisedPoint t y)
          (hCont x y hx hy) hPath.continuousAt
      exact hAt.continuousWithinAt
  have hVert (x : ℝ) (hx : x ∈ Set.Icc cutoff q) :
      (∫ y in 0..r, f (schwingerRaisedPoint x y) * I) =
        P (schwingerRaisedPoint x r) - P (schwingerRaisedPoint x 0) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => P (schwingerRaisedPoint x y))
    · intro y hy
      rw [Set.uIcc_of_le hr.le] at hy
      have hPath : HasDerivAt (fun t => schwingerRaisedPoint x t) I y := by
        simpa only [schwingerRaisedPoint, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
      simpa only [smul_eq_mul, mul_comm I, Function.comp_def] using
        (hDeriv x y hx hy).scomp y hPath
    · apply ContinuousOn.intervalIntegrable
      intro y hy
      rw [Set.uIcc_of_le hr.le] at hy
      have hPath : Continuous (fun t => schwingerRaisedPoint x t) := by
        unfold schwingerRaisedPoint
        fun_prop
      have hAt : ContinuousAt (fun t => f (schwingerRaisedPoint x t)) y :=
        ContinuousAt.comp' (f := schwingerRaisedPoint x) (hCont x y hx hy) hPath.continuousAt
      have hMul : ContinuousAt (fun t => f (schwingerRaisedPoint x t) * I) y :=
        ContinuousAt.mul hAt (show ContinuousAt (fun _ : ℝ => I) y from continuousAt_const)
      exact hMul.continuousWithinAt
  have hBelow (x : ℝ) : schwingerRaisedPoint x 0 = x := by
    simp only [schwingerRaisedPoint, Complex.ofReal_zero, zero_mul, add_zero]
  have hBottom : (∫ t in cutoff..q, f (t : ℂ)) = P (q : ℂ) - P (cutoff : ℂ) := by
    simpa only [hBelow] using hHoriz 0 ⟨le_rfl, hr.le⟩
  change (∫ t in cutoff..q, f (t : ℂ)) = _
  rw [hVert cutoff ⟨le_rfl, hq⟩, hVert q ⟨hq, le_rfl⟩, hHoriz r ⟨hr.le, le_rfl⟩,
    hBottom, hBelow, hBelow]
  abel

private theorem schwinger_terminal_exp_den_bound (b ε y : ℝ) (N : ℕ)
    (hb : 0 < b) (hε : 0 ≤ ε) (hy : 0 ≤ y) (hPhase : 2 * ε * y ≤ Real.pi / 2) :
    let q := (2 * (N : ℝ) + 1) * (Real.pi / (2 * b))
    1 ≤ ‖1 - Complex.exp (-2 * (schwingerClockwiseField b ε * schwingerRaisedPoint q y))‖ := by
  dsimp only
  let q := (2 * (N : ℝ) + 1) * (Real.pi / (2 * b))
  let w := -2 * (schwingerClockwiseField b ε * schwingerRaisedPoint q y)
  have hq : 2 * b * q = (N : ℝ) * (2 * Real.pi) + Real.pi := by
    dsimp only [q]
    field_simp [hb.ne'] <;> ring
  have hIm : w.im = (Real.pi - 2 * ε * y) + (N : ℝ) * (2 * Real.pi) := by
    simp only [w, schwingerClockwiseField, schwingerRaisedPoint, Complex.mul_im, Complex.mul_re,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    norm_num
    linarith only [hq]
  have hC : Real.cos w.im = -Real.cos (2 * ε * y) := by
    rw [hIm, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
  have hCos : 0 ≤ Real.cos (2 * ε * y) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by have h := mul_nonneg (mul_nonneg zero_le_two hε) hy; linarith [Real.pi_pos]) hPhase
  have hExp : (Complex.exp w).re ≤ 0 := by
    rw [Complex.exp_re, hC]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (neg_nonpos.mpr hCos)
  calc
    1 ≤ (1 - Complex.exp w).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith only [hExp]
    _ ≤ |(1 - Complex.exp w).re| := le_abs_self _
    _ ≤ _ := Complex.abs_re_le_norm _

private theorem schwinger_electric_raised_sine_ne_zero (b x y : ℝ) (hb : 0 < b) (hy : 0 < y) :
    Complex.sin ((b : ℂ) * schwingerRaisedPoint x y) ≠ 0 := by
  intro h
  obtain ⟨j, hj⟩ := Complex.sin_eq_zero_iff.mp h
  rw [← Complex.ofReal_intCast] at hj
  have hIm : b * y = 0 := by
    simpa [schwingerRaisedPoint, Complex.mul_im, Complex.add_im] using congrArg Complex.im hj
  exact (mul_pos hb hy).ne' hIm

private theorem schwinger_clockwise_field_zero (b : ℝ) :
    schwingerClockwiseField b 0 = -(b : ℂ) * I := by
  simp only [schwingerClockwiseField, Complex.ofReal_zero, zero_sub, neg_mul]

private theorem schwinger_clockwise_path_limit_at_zero (b m a d : ℝ)
    (γ w : ℝ → ℂ) (hγ : Continuous γ) (hw : Continuous w)
    (hSafe : ∀ t ∈ Set.uIcc a d, Complex.sin ((b : ℂ) * γ t) ≠ 0) :
    Tendsto (fun ε : ℝ => ∫ t in a..d,
      schwingerMagneticProperTimeKernel (schwingerClockwiseField b ε) m (γ t) * w t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in a..d, schwingerMagneticProperTimeKernel
        (schwingerClockwiseField b 0) m (γ t) * w t)) := by
  rw [schwinger_clockwise_field_zero]
  simp_rw [schwinger_magnetic_proper_time_rotate]
  exact schwinger_clockwise_path_integral_limit b m a d γ w hγ hw hSafe

set_option maxHeartbeats 650000 in
/-- Removing the proper-time cutoff at each positive clockwise parameter,
then taking the electric boundary, gives the same causal imaginary density
as the finite-first contour prescription. -/
theorem schwinger_clockwise_infinite_decay (b m cutoff : ℝ) (hb : 0 < b) (hm : 0 < m)
    (hCutoff : 0 < cutoff) (hCutoffh : cutoff ≤ Real.pi / (2 * b)) :
    Tendsto (fun ε => 2 * (schwingerClockwiseInfiniteIntegral b m cutoff ε).im)
      (𝓝[>] (0 : ℝ)) (𝓝 (schwingerCausalProperTimeDecay b m cutoff)) := by
  let h := Real.pi / (2 * b)
  let r := h / 2
  let q (N : ℕ) := (2 * (N : ℝ) + 1) * h
  let K := schwingerClockwiseField b
  let f (ε : ℝ) := schwingerMagneticProperTimeKernel (K ε) m
  let F (ε x : ℝ) := f ε (schwingerRaisedPoint x r)
  let V (ε x : ℝ) := ∫ y in 0..r, f ε (schwingerRaisedPoint x y) * I
  let H (ε : ℝ) := ∫ x in Set.Ioi cutoff, F ε x
  let A (ε : ℝ) := V ε cutoff + H ε
  have hh : 0 < h := div_pos Real.pi_pos (mul_pos two_pos hb)
  have hr : 0 < r := half_pos hh
  have hrh : r < h := half_lt_self hh
  have hqN (N : ℕ) : cutoff ≤ q N := hCutoffh.trans (by
    dsimp only [q]
    nlinarith only [hh, mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hh.le])
  have hq : Tendsto q atTop atTop := by
    have h := ((tendsto_atTop_add_const_right atTop (1 : ℝ)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop two_pos))).atTop_mul_const hh
    exact h
  let c := 1 - Real.exp (-2 * (b * r))
  have hbr : 0 < b * r := mul_pos hb hr
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hbr]))
  have hSafeRay (ε : ℝ) (hε : 0 ≤ ε) (x : ℝ) (hx : cutoff ≤ x) :
      0 ≤ (K ε * schwingerRaisedPoint x r).re ∧
        c ≤ ‖1 - Complex.exp (-2 * (K ε * schwingerRaisedPoint x r))‖ := by
    have H : b * r ≤ (K ε * schwingerRaisedPoint x r).re := by
      rw [schwinger_raised_field_re]
      exact le_add_of_nonneg_left (mul_nonneg hε (hCutoff.le.trans hx))
    exact ⟨hbr.le.trans H, schwinger_exp_den_bound _ _ H⟩
  have hHInt (ε : ℝ) (hε : 0 ≤ ε) : IntegrableOn (F ε) (Set.Ioi cutoff) :=
    schwinger_kernel_on_ray_integrable (K ε) m cutoff r ‖K ε‖ c hm hCutoff le_rfl hc (hSafeRay ε hε)
  have hHH (ε : ℝ) (hε : 0 ≤ ε) :
      Tendsto (fun N => ∫ x in cutoff..q N, F ε x) atTop (𝓝 (H ε)) :=
    intervalIntegral_tendsto_integral_Ioi cutoff (hHInt ε hε) hq
  let e := min 1 (Real.pi / (4 * r))
  have he : 0 < e := lt_min zero_lt_one (div_pos Real.pi_pos (mul_pos (by norm_num) hr))
  have hSmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < e := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds he)] with ε hε hel
    exact ⟨hε, hel⟩
  have hKBound (ε : ℝ) (hε : 0 ≤ ε) (hεe : ε ≤ e) : ‖K ε‖ ≤ 1 + b := by
    have h := norm_sub_le (ε : ℂ) ((b : ℂ) * I)
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hb.le,
      Complex.norm_of_nonneg hε] at h
    exact h.trans (add_le_add_left (hεe.trans (min_le_left _ _)) b)
  have hHT : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) := by
    let C := ((1 + b) * (2 / c) / cutoff ^ 2 + 1 / cutoff ^ 3 + (1 + b) ^ 2 / (3 * cutoff)) /
      (8 * Real.pi ^ 2)
    apply MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun x => C * Real.exp (-m ^ 2 * x))
    · have hPath : Continuous (fun x => schwingerRaisedPoint x r) := by
        unfold schwingerRaisedPoint
        fun_prop
      exact Eventually.of_forall fun ε =>
        (schwinger_kernel_path_measurable (K ε) m _ hPath).aestronglyMeasurable
    · filter_upwards [hSmall] with ε hε
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
      have hx' := (show cutoff < x from hx).le
      have h := schwinger_kernel_exponential_bound (K ε) (schwingerRaisedPoint x r) m
        cutoff (1 + b) c hCutoff (by simpa only [schwinger_raised_point_re] using hx')
        (hKBound ε hε.1.le hε.2.le) hc (hSafeRay ε hε.1.le x hx').2
        (hSafeRay ε hε.1.le x hx').1
      simpa only [F, f, C, schwinger_raised_point_re] using h
    · exact (exp_neg_integrableOn_Ioi cutoff (pow_pos hm 2)).const_mul C
    · refine ae_of_all _ fun x => ?_
      have hPoint : Tendsto (fun ε => F ε x) (𝓝[>] 0)
          (𝓝 (schwingerProperTimeKernel b m (schwingerRaisedPoint x r))) :=
        schwinger_electric_kernel_clockwise_boundary b m (schwingerRaisedPoint x r)
          (schwinger_electric_raised_sine_ne_zero b x r hb hr)
      have hZero : F 0 x = schwingerProperTimeKernel b m (schwingerRaisedPoint x r) := by
        change schwingerMagneticProperTimeKernel (schwingerClockwiseField b 0) m
          (schwingerRaisedPoint x r) = _
        rw [schwinger_clockwise_field_zero, schwinger_magnetic_proper_time_rotate]
      rw [hZero]
      exact hPoint
  have hLineT (N : ℕ) :
      Tendsto (fun ε => ∫ x in cutoff..q N, F ε x) (𝓝[>] 0)
        (𝓝 (∫ x in cutoff..q N, F 0 x)) := by
    have hPath : Continuous (fun x => schwingerRaisedPoint x r) := by
      unfold schwingerRaisedPoint
      fun_prop
    have h := schwinger_clockwise_path_limit_at_zero b m cutoff (q N)
      (fun x => schwingerRaisedPoint x r) (fun _ => 1) hPath continuous_const
      (fun x _ => schwinger_electric_raised_sine_ne_zero b x r hb hr)
    simpa only [mul_one] using h
  have hVt (x : ℝ) (hSin : Complex.sin ((b : ℂ) * (x : ℂ)) ≠ 0) :
      Tendsto (fun ε => V ε x) (𝓝[>] 0) (𝓝 (V 0 x)) := by
    have hSafe (y : ℝ) (hy : y ∈ Set.uIcc 0 r) :
        Complex.sin ((b : ℂ) * schwingerRaisedPoint x y) ≠ 0 := by
      rw [Set.uIcc_of_le hr.le] at hy
      rcases hy.1.eq_or_lt with h0 | hp
      · simpa only [schwingerRaisedPoint, ← h0, Complex.ofReal_zero, zero_mul, add_zero] using hSin
      · exact schwinger_electric_raised_sine_ne_zero b x y hb hp
    have hPath : Continuous (schwingerRaisedPoint x) := by
      unfold schwingerRaisedPoint
      fun_prop
    exact schwinger_clockwise_path_limit_at_zero b m 0 r (schwingerRaisedPoint x) (fun _ => I)
      hPath continuous_const hSafe
  have hSincutoff : Complex.sin ((b : ℂ) * (cutoff : ℂ)) ≠ 0 := by
    have hHalf : b * h = Real.pi / 2 := by dsimp only [h]; field_simp [hb.ne'] <;> ring
    have hlt : b * cutoff < Real.pi := by
      have H := mul_le_mul_of_nonneg_left hCutoffh hb.le
      change b * cutoff ≤ b * h at H
      linarith only [H, hHalf, Real.pi_pos]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hCutoff) hlt).ne'
  have hSinQ (N : ℕ) : Complex.sin ((b : ℂ) * (q N : ℂ)) ≠ 0 := by
    have hEq : q N = schwingerProperTimePole b N - h := by
      dsimp only [q, h, schwingerProperTimePole]
      field_simp [hb.ne'] <;> ring
    refine schwinger_electric_cell_sine_ne_zero b hb N (q N : ℂ) ?_ ?_ ?_
    · rw [Complex.ofReal_re, hEq]
    · rw [Complex.ofReal_re, hEq]
      linarith only [hh]
    · intro H
      have h := Complex.ofReal_injective H
      linarith only [h, hEq, hh]
  have hVT (ε : ℝ) (hε : 0 ≤ ε) (hεe : ε ≤ e) :
      Tendsto (fun N => V ε (q N)) atTop (𝓝 0) := by
    let C := ((1 + b) * (2 / 1) / cutoff ^ 2 + 1 / cutoff ^ 3 + (1 + b) ^ 2 / (3 * cutoff)) /
      (8 * Real.pi ^ 2)
    have hB (N : ℕ) : ‖V ε (q N)‖ ≤ (r * C) * Real.exp (-m ^ 2 * q N) := by
      have hNorm (y : ℝ) (hy : y ∈ Set.uIoc 0 r) :
          ‖f ε (schwingerRaisedPoint (q N) y) * I‖ ≤ C * Real.exp (-m ^ 2 * q N) := by
        have hy' := uIoc_subset_uIcc hy
        rw [Set.uIcc_of_le hr.le] at hy'
        have he' : ε ≤ Real.pi / (4 * r) := hεe.trans (min_le_right _ _)
        have hPhase : 2 * ε * y ≤ Real.pi / 2 := by
          have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hr)).mp he'
          nlinarith only [h, mul_le_mul_of_nonneg_left hy'.2 hε]
        have hPos : 0 ≤ (K ε * schwingerRaisedPoint (q N) y).re := by
          rw [schwinger_raised_field_re]
          exact add_nonneg (mul_nonneg hε (hCutoff.le.trans (hqN N))) (mul_nonneg hb.le hy'.1)
        have h := schwinger_kernel_exponential_bound (K ε) (schwingerRaisedPoint (q N) y) m
          cutoff (1 + b) 1 hCutoff (by simpa only [schwinger_raised_point_re] using hqN N)
          (hKBound ε hε hεe) zero_lt_one
          (schwinger_terminal_exp_den_bound b ε y N hb hε hy'.1 hPhase) hPos
        simpa only [C, f, norm_mul, Complex.norm_I, mul_one, schwinger_raised_point_re] using h
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hNorm
      rw [sub_zero, abs_of_pos hr] at h
      exact h.trans_eq (by ring)
    have hExp : Tendsto (fun N => Real.exp (-m ^ 2 * q N)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (hq.const_mul_atTop_of_neg (neg_lt_zero.mpr (pow_pos hm 2)))
    exact squeeze_zero_norm hB (by simpa only [mul_zero] using hExp.const_mul (r * C))
  have hRealEq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      schwingerClockwiseInfiniteIntegral b m cutoff ε = A ε := by
    filter_upwards [hSmall] with ε hε
    have hLeft : Tendsto (fun N => schwingerClockwiseRealIntegral b m cutoff ε N) atTop
        (𝓝 (schwingerClockwiseInfiniteIntegral b m cutoff ε)) :=
      intervalIntegral_tendsto_integral_Ioi cutoff
        (schwinger_clockwise_real_integrable b m cutoff ε hm hCutoff hε.1) hq
    have hRight := ((hHH ε hε.1.le).const_add (V ε cutoff)).sub (hVT ε hε.1.le hε.2.le)
    have hExact (N : ℕ) : schwingerClockwiseRealIntegral b m cutoff ε N =
        V ε cutoff + (∫ x in cutoff..q N, F ε x) - V ε (q N) :=
      schwinger_rectangle_deformation b m cutoff (q N) ε r hb hε.1 hCutoff (hqN N) hr
    exact tendsto_nhds_unique hLeft (by
      simpa only [sub_zero, A] using hRight.congr (fun N => (hExact N).symm))
  have hFinite (N : ℕ) :
      schwingerProperTimeContour b m cutoff r N =
        V 0 cutoff + (∫ x in cutoff..q N, F 0 x) - V 0 (q N) := by
    have hL := schwinger_clockwise_finite_boundary b m cutoff r N hb hCutoff hCutoffh hr hrh
    have hR : Tendsto (fun ε => schwingerClockwiseRealIntegral b m cutoff ε N) (𝓝[>] 0)
        (𝓝 (V 0 cutoff + (∫ x in cutoff..q N, F 0 x) - V 0 (q N))) := by
      refine (((hVt cutoff hSincutoff).add (hLineT N)).sub (hVt (q N) (hSinQ N))).congr' ?_
      filter_upwards [hSmall] with ε hε
      exact (schwinger_rectangle_deformation b m cutoff (q N) ε r hb hε.1 hCutoff (hqN N) hr).symm
    exact tendsto_nhds_unique hL hR
  have hContour :
      Tendsto (fun N => schwingerProperTimeContour b m cutoff r N) atTop (𝓝 (A 0)) := by
    have ht := ((hHH 0 le_rfl).const_add (V 0 cutoff)).sub (hVT 0 le_rfl he.le)
    simpa only [sub_zero, A] using ht.congr (fun N => (hFinite N).symm)
  have hNormTarget : 2 * (A 0).im = schwingerCausalProperTimeDecay b m cutoff := by
    have h1 := ((Complex.continuous_im.tendsto _).comp hContour).const_mul 2
    have h2 := schwinger_clockwise_ordered_decay b m cutoff hb hCutoff hCutoffh
    apply tendsto_nhds_unique h1
    apply h2.congr
    intro N
    have h := (Complex.continuous_im.tendsto _).comp
      (schwinger_clockwise_finite_boundary b m cutoff r N hb hCutoff hCutoffh hr hrh)
    exact (h.const_mul 2).limUnder_eq
  have hAT := (hVt cutoff hSincutoff).add hHT
  have hFull : Tendsto (schwingerClockwiseInfiniteIntegral b m cutoff) (𝓝[>] 0) (𝓝 (A 0)) :=
    hAT.congr' (Filter.EventuallyEq.symm hRealEq)
  have h := ((Complex.continuous_im.tendsto _).comp hFull).const_mul 2
  rwa [hNormTarget] at h

end Coelestis.QuantumFieldTheory
