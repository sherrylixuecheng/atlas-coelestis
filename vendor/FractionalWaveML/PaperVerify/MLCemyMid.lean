import PaperVerify.MLCemySmall

/-! # ML zeros paper: [CEMY, Prop. 2.5(i)] for `1/2 < α ≤ 3/5`

We show `Im E_α(-ix) < 0` for `1/2 < α ≤ 3/5`, `x > 0`, from the Hankel representation
`E_α(-ix) = α⁻¹ e^w - (sin πα/π) ∫₀^∞ e^{-r} r^{α-1} z/D(r) dr` (`hankel_rep`):

* `J_pos`: `Im ∫ ... = x ∫₀^∞ e^{-r} r^{α-1} (x² - r^{2α})/Q(r) dr > 0`, by the symmetry
  `r ↦ T²/r`, `T = x^{1/α}`, which maps `(0,T)` onto `(T,∞)` and turns the integrand into minus
  itself up to the factor `e^{-T²/r}` in place of `e^{-r}`;
* for `t = x^{1/α} ≤ 2π`: `Im e^w = -e^{Re w} sin(t sin(π/2α)) ≤ 0` since `t sin(π/2α) ≤ π`;
* for `t > 2π`: `|e^w| ≤ e^{-0.86 t}` is smaller than the lower bound `J_lower` for the integral.

This removes the [CEMY] hypothesis from `thm_main` (`thm_main_noCEMY`). -/

open Complex Real Set MeasureTheory Filter Topology

namespace PaperVerify.MLTail

open PaperVerify.MLZeros

/-- `Q(r) = (r^{2α} - x²)² + (2x r^α c)²` -/
noncomputable def Qc (α x c r : ℝ) : ℝ := ((r ^ α) ^ 2 - x ^ 2) ^ 2 + (2 * x * r ^ α * c) ^ 2

/-- the imaginary-part integrand `e^{-r} r^{α-1} (x² - r^{2α})/Q(r)` -/
noncomputable def gI (α x c r : ℝ) : ℝ :=
  Real.exp (-r) * r ^ (α - 1) * ((x ^ 2 - (r ^ α) ^ 2) / Qc α x c r)

lemma Qc_lower (α x c r : ℝ) : 4 * c ^ 2 * (1 - c ^ 2) * x ^ 4 ≤ Qc α x c r := by
  have : Qc α x c r - 4 * c ^ 2 * (1 - c ^ 2) * x ^ 4 = ((r ^ α) ^ 2 + x ^ 2 * (2 * c ^ 2 - 1)) ^ 2 := by
    unfold Qc; ring
  nlinarith [sq_nonneg ((r ^ α) ^ 2 + x ^ 2 * (2 * c ^ 2 - 1))]

lemma Qc_pos {α x c : ℝ} (hx : 0 < x) (hc : c ≠ 0) (hc1 : c ^ 2 < 1) (r : ℝ) : 0 < Qc α x c r := by
  have h1 : 0 < c ^ 2 := by positivity
  have h2 : 0 < 1 - c ^ 2 := by linarith
  exact lt_of_lt_of_le (by positivity) (Qc_lower α x c r)

lemma Qc_upper {α x c : ℝ} (hc1 : c ^ 2 < 1) (r : ℝ) : Qc α x c r ≤ ((r ^ α) ^ 2 + x ^ 2) ^ 2 := by
  unfold Qc
  have : (2 * x * r ^ α * c) ^ 2 ≤ 4 * x ^ 2 * (r ^ α) ^ 2 := by
    have : (2 * x * r ^ α * c) ^ 2 = 4 * x ^ 2 * (r ^ α) ^ 2 * c ^ 2 := by ring
    rw [this]
    have := sq_nonneg (x * r ^ α)
    nlinarith
  nlinarith

/-- the constant `K = 2|c|√(1-c²) x²` with `K² ≤ Q` -/
lemma ratio_le {α x c : ℝ} (hx : 0 < x) (hc : c ≠ 0) (hc1 : c ^ 2 < 1) (r : ℝ) :
    |(x ^ 2 - (r ^ α) ^ 2) / Qc α x c r| ≤ 1 / (2 * |c| * Real.sqrt (1 - c ^ 2) * x ^ 2) := by
  have hQ := Qc_pos (α := α) hx hc hc1 r
  set K := 2 * |c| * Real.sqrt (1 - c ^ 2) * x ^ 2
  have hK : 0 < K := by
    have : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 (by linarith)
    have : 0 < |c| := abs_pos.2 hc
    positivity
  have hK2 : K ^ 2 ≤ Qc α x c r := by
    have : K ^ 2 = 4 * c ^ 2 * (1 - c ^ 2) * x ^ 4 := by
      simp only [K]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), sq_abs]; ring
    rw [this]; exact Qc_lower α x c r
  have ha2 : (x ^ 2 - (r ^ α) ^ 2) ^ 2 ≤ Qc α x c r := by
    unfold Qc; nlinarith [sq_nonneg (2 * x * r ^ α * c)]
  rw [abs_div, abs_of_pos hQ, div_le_div_iff₀ hQ hK, one_mul]
  have := sq_nonneg (|x ^ 2 - (r ^ α) ^ 2| - K)
  have e : |x ^ 2 - (r ^ α) ^ 2| ^ 2 = (x ^ 2 - (r ^ α) ^ 2) ^ 2 := sq_abs _
  nlinarith

lemma continuousOn_gI {α x c : ℝ} (hx : 0 < x) (hc : c ≠ 0) (hc1 : c ^ 2 < 1) :
    ContinuousOn (gI α x c) (Ioi 0) := by
  have h1 : ContinuousOn (fun r : ℝ => r ^ α) (Ioi 0) := fun r hr =>
    (Real.continuousAt_rpow_const r α (Or.inl (ne_of_gt hr))).continuousWithinAt
  have h2 : ContinuousOn (fun r : ℝ => r ^ (α - 1)) (Ioi 0) := fun r hr =>
    (Real.continuousAt_rpow_const r (α - 1) (Or.inl (ne_of_gt hr))).continuousWithinAt
  have hQ : ContinuousOn (fun r => Qc α x c r) (Ioi 0) := by
    unfold Qc
    exact (((h1.pow 2).sub continuousOn_const).pow 2).add
      (((continuousOn_const.mul h1).mul continuousOn_const).pow 2)
  unfold gI
  exact ((Real.continuous_exp.comp_continuousOn continuousOn_id.neg).mul h2).mul
    ((continuousOn_const.sub (h1.pow 2)).div hQ fun r _ => (Qc_pos hx hc hc1 r).ne')

lemma integrableOn_gI {α x c : ℝ} (hα : 0 < α) (hx : 0 < x) (hc : c ≠ 0) (hc1 : c ^ 2 < 1) :
    IntegrableOn (gI α x c) (Ioi 0) := by
  set B := 1 / (2 * |c| * Real.sqrt (1 - c ^ 2) * x ^ 2)
  have hint : IntegrableOn (fun r : ℝ => B * (r ^ (α - 1) * Real.exp (-(1 * r)))) (Ioi 0) :=
    (PaperVerify.Fractional.integrableOn_rpow_mul_exp_neg (q := α - 1) (s := 1) (by linarith)
      one_pos).const_mul B
  refine hint.mono' ((continuousOn_gI hx hc hc1).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
  have hr' : (0:ℝ) < r := hr
  unfold gI
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.rpow_pos_of_pos hr' _), one_mul]
  have := ratio_le (α := α) hx hc hc1 r
  have h0 : 0 ≤ Real.exp (-r) * r ^ (α - 1) := by positivity
  calc Real.exp (-r) * r ^ (α - 1) * |(x ^ 2 - (r ^ α) ^ 2) / Qc α x c r|
      ≤ Real.exp (-r) * r ^ (α - 1) * B := mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

/-- the symmetry `r ↦ T²/r`, `T = x^{1/α}` -/
lemma gI_sym {α x c : ℝ} (hα : 0 < α) (hx : 0 < x) (hc : c ≠ 0) (hc1 : c ^ 2 < 1) {s : ℝ} (hs : 0 < s) :
    gI α x c s + |-(x ^ (1 / α)) ^ 2 / s ^ 2| * gI α x c ((x ^ (1 / α)) ^ 2 / s) =
      s ^ (α - 1) * ((x ^ 2 - (s ^ α) ^ 2) / Qc α x c s) *
        (Real.exp (-s) - Real.exp (-((x ^ (1 / α)) ^ 2 / s))) := by
  set T := x ^ (1 / α)
  have hT : 0 < T := Real.rpow_pos_of_pos hx _
  have hTα : T ^ α = x := by
    simp only [T]; rw [← Real.rpow_mul hx.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  set u := s ^ α
  have hu : 0 < u := Real.rpow_pos_of_pos hs _
  have hsa : s ^ (α - 1) = u / s := by rw [Real.rpow_sub_one hs.ne']
  have hT2 : (T ^ 2 / s) ^ α = x ^ 2 / u := by
    rw [Real.div_rpow (by positivity) hs.le, ← Real.rpow_natCast, ← Real.rpow_mul hT.le, mul_comm,
      Real.rpow_mul hT.le, hTα, Real.rpow_natCast]
  have hT2a : (T ^ 2 / s) ^ (α - 1) = x ^ 2 / u / (T ^ 2 / s) := by
    rw [Real.rpow_sub_one (by positivity), hT2]
  have hQ := Qc_pos (α := α) hx hc hc1 s
  have hQT : Qc α x c (T ^ 2 / s) = x ^ 4 * Qc α x c s / u ^ 4 := by
    unfold Qc; rw [hT2]; field_simp; ring
  have hQT' : 0 < Qc α x c (T ^ 2 / s) := Qc_pos hx hc hc1 _
  rw [abs_div, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  unfold gI
  rw [hT2a, hT2, hQT, hsa]
  field_simp
  ring

/-- the image of `(0,T)` under `r ↦ T²/r` is `(T,∞)` -/
lemma image_inv {T : ℝ} (hT : 0 < T) : (fun r : ℝ => T ^ 2 / r) '' Ioo 0 T = Ioi T := by
  ext y
  simp only [mem_image, mem_Ioo, mem_Ioi]
  constructor
  · rintro ⟨r, ⟨hr0, hrT⟩, rfl⟩
    rw [lt_div_iff₀ hr0]; nlinarith
  · intro hy
    have hy0 : 0 < y := by linarith
    refine ⟨T ^ 2 / y, ⟨by positivity, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ hy0]; nlinarith
    · field_simp

/-- the integrand on `(0,T)` after folding -/
noncomputable def Gf (α x c r : ℝ) : ℝ :=
  r ^ (α - 1) * ((x ^ 2 - (r ^ α) ^ 2) / Qc α x c r) *
    (Real.exp (-r) - Real.exp (-((x ^ (1 / α)) ^ 2 / r)))

lemma Gf_pos {α x c : ℝ} (hα : 0 < α) (hx : 0 < x) (hc : c ≠ 0) (hc1 : c ^ 2 < 1) {r : ℝ}
    (hr : r ∈ Ioo 0 (x ^ (1 / α))) : 0 < Gf α x c r := by
  set T := x ^ (1 / α)
  obtain ⟨hr0, hrT⟩ := hr
  have hTα : T ^ α = x := by
    simp only [T]; rw [← Real.rpow_mul hx.le, one_div_mul_cancel hα.ne', Real.rpow_one]
  have hu : r ^ α < x := by
    rw [← hTα]; exact Real.rpow_lt_rpow hr0.le hrT hα
  have hu0 : 0 < r ^ α := Real.rpow_pos_of_pos hr0 _
  have h1 : 0 < x ^ 2 - (r ^ α) ^ 2 := by nlinarith
  have h2 : r < T ^ 2 / r := by rw [lt_div_iff₀ hr0]; nlinarith
  have h3 : Real.exp (-(T ^ 2 / r)) < Real.exp (-r) := Real.exp_lt_exp.2 (by linarith)
  unfold Gf
  have := Qc_pos (α := α) hx hc hc1 r
  have := Real.rpow_pos_of_pos hr0 (α - 1)
  have : 0 < Real.exp (-r) - Real.exp (-(T ^ 2 / r)) := by linarith
  positivity

/-- **folding**: `∫₀^∞ gI = ∫₀^T G`, `G > 0` on `(0,T)`. -/
theorem J_fold {α x c : ℝ} (hα : 0 < α) (hx : 0 < x) (hc : c ≠ 0) (hc1 : c ^ 2 < 1) :
    IntegrableOn (Gf α x c) (Ioo 0 (x ^ (1 / α))) ∧
      ∫ r in Ioi 0, gI α x c r = ∫ r in Ioo 0 (x ^ (1 / α)), Gf α x c r := by
  set T := x ^ (1 / α)
  have hT : 0 < T := Real.rpow_pos_of_pos hx _
  have hg := integrableOn_gI hα hx hc hc1
  have hd : ∀ r ∈ Ioo 0 T, HasDerivWithinAt (fun r : ℝ => T ^ 2 / r) (-(T ^ 2) / r ^ 2) (Ioo 0 T) r := by
    intro r hr
    have hr0 : r ≠ 0 := ne_of_gt hr.1
    have := (hasDerivAt_inv hr0).const_mul (T ^ 2)
    refine (this.congr_deriv ?_).hasDerivWithinAt.congr_of_mem (fun y _ => ?_) hr
    · field_simp
    · simp [div_eq_mul_inv]
    -- placeholder
  have hinj : InjOn (fun r : ℝ => T ^ 2 / r) (Ioo 0 T) := by
    intro a ha b hb hab
    have : T ^ 2 / a = T ^ 2 / b := hab
    have ha0 := ha.1; have hb0 := hb.1
    field_simp at this
    nlinarith [sq_pos_of_pos hT]
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj (gI α x c)
  have hiv := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj
    (gI α x c)).1
  rw [image_inv hT] at hcv hiv
  have hiv' := hiv (hg.mono_set (Ioi_subset_Ioi hT.le))
  simp only [smul_eq_mul] at hcv hiv'
  have hg1 : IntegrableOn (gI α x c) (Ioo 0 T) := hg.mono_set Ioo_subset_Ioi_self
  have hsum : IntegrableOn (fun r => gI α x c r + |-(T ^ 2) / r ^ 2| * gI α x c (T ^ 2 / r))
      (Ioo 0 T) := hg1.add hiv'
  have heq : EqOn (fun r => gI α x c r + |-(T ^ 2) / r ^ 2| * gI α x c (T ^ 2 / r)) (Gf α x c)
      (Ioo 0 T) := fun r hr => by
    have := gI_sym hα hx hc hc1 hr.1
    simp only [Gf]; convert this using 3
  refine ⟨hsum.congr_fun heq measurableSet_Ioo, ?_⟩
  have hsplit : Ioi (0:ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT.le).symm
  rw [hsplit, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Ioi_subset_Ioi hT.le)), hcv,
    integral_Ioc_eq_integral_Ioo, ← integral_add hg1 hiv']
  exact setIntegral_congr_fun measurableSet_Ioo heq

/-- **positivity** `∫₀^∞ e^{-r} r^{α-1} (x² - r^{2α})/Q(r) dr > 0` -/
theorem J_pos {α x c : ℝ} (hα : 0 < α) (hx : 0 < x) (hc : c ≠ 0) (hc1 : c ^ 2 < 1) :
    0 < ∫ r in Ioi 0, gI α x c r := by
  obtain ⟨hi, he⟩ := J_fold hα hx hc hc1
  rw [he]
  have hT : 0 < x ^ (1 / α) := Real.rpow_pos_of_pos hx _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun r hr => Gf_pos hα hx hc hc1 hr) hT
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le]
  exact hi

/-- **lower bound** for `T = x^{1/α} ≥ 1`, `x > 1`:
`∫₀^∞ gI ≥ α⁻¹ (x²-1)/(x²+1)² (e^{-1} - e^{-T²})`. -/
theorem J_lower {α x c : ℝ} (hα : 0 < α) (hx1 : 1 < x) (hc : c ≠ 0) (hc1 : c ^ 2 < 1)
    (hT1 : 1 ≤ x ^ (1 / α)) :
    (x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 * (Real.exp (-1) - Real.exp (-((x ^ (1 / α)) ^ 2))) / α ≤
      ∫ r in Ioi 0, gI α x c r := by
  have hx : 0 < x := by linarith
  set T := x ^ (1 / α)
  obtain ⟨hi, he⟩ := J_fold hα hx hc hc1
  rw [he]
  set D := (x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 * (Real.exp (-1) - Real.exp (-(T ^ 2)))
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have hD0 : 0 ≤ D := by
    have : Real.exp (-(T ^ 2)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have : 0 ≤ x ^ 2 - 1 := by nlinarith
    unfold D; positivity
  -- `∫_{(0,1)} r^{α-1} = 1/α`
  have hr1 : IntegrableOn (fun r : ℝ => r ^ (α - 1)) (Ioo 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := α - 1) (by linarith)
    rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at this
  have hint1 : ∫ r in Ioo (0:ℝ) 1, r ^ (α - 1) = 1 / α := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    simp only [sub_add_cancel, Real.one_rpow, Real.zero_rpow hα.ne', sub_zero]
  have hmono : ∫ r in Ioo (0:ℝ) 1, Gf α x c r ≤ ∫ r in Ioo 0 T, Gf α x c r := by
    refine setIntegral_mono_set hi ?_ (Eventually.of_forall (Ioo_subset_Ioo_right hT1))
    exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun r hr =>
      (Gf_pos hα hx hc hc1 hr).le)
  have hpt : ∀ r ∈ Ioo (0:ℝ) 1, r ^ (α - 1) * D ≤ Gf α x c r := by
    intro r hr
    obtain ⟨hr0, hr1'⟩ := hr
    have hu0 : 0 < r ^ α := Real.rpow_pos_of_pos hr0 _
    have hu1 : r ^ α ≤ 1 := Real.rpow_le_one hr0.le hr1'.le hα.le
    have hQ := Qc_pos (α := α) hx hc hc1 r
    have hQu : Qc α x c r ≤ (1 + x ^ 2) ^ 2 := by
      refine (Qc_upper hc1 r).trans ?_
      have : (r ^ α) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hrat : (x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 ≤ (x ^ 2 - (r ^ α) ^ 2) / Qc α x c r := by
      rw [div_le_div_iff₀ (by positivity) hQ]
      have h1 : x ^ 2 - 1 ≤ x ^ 2 - (r ^ α) ^ 2 := by nlinarith
      have h2 : 0 ≤ x ^ 2 - 1 := by nlinarith
      calc (x ^ 2 - 1) * Qc α x c r ≤ (x ^ 2 - 1) * (x ^ 2 + 1) ^ 2 := by
            apply mul_le_mul_of_nonneg_left _ h2; linarith
        _ ≤ (x ^ 2 - (r ^ α) ^ 2) * (x ^ 2 + 1) ^ 2 := by
            apply mul_le_mul_of_nonneg_right h1 (by positivity)
    have hexp : Real.exp (-1) - Real.exp (-(T ^ 2)) ≤ Real.exp (-r) - Real.exp (-(T ^ 2 / r)) := by
      have a : Real.exp (-1) ≤ Real.exp (-r) := Real.exp_le_exp.2 (by linarith)
      have b : Real.exp (-(T ^ 2 / r)) ≤ Real.exp (-(T ^ 2)) := by
        apply Real.exp_le_exp.2; rw [neg_le_neg_iff, le_div_iff₀ hr0]; nlinarith
      linarith
    have hE0 : 0 ≤ Real.exp (-1) - Real.exp (-(T ^ 2)) := by
      have : Real.exp (-(T ^ 2)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      linarith
    have hrat0 : 0 ≤ (x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 := by
      have : 0 ≤ x ^ 2 - 1 := by nlinarith
      positivity
    have hra := Real.rpow_pos_of_pos hr0 (α - 1)
    unfold Gf D
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hrat hexp hE0 (le_trans hrat0 hrat)) hra.le
  have hcomp : ∫ r in Ioo (0:ℝ) 1, r ^ (α - 1) * D ≤ ∫ r in Ioo (0:ℝ) 1, Gf α x c r :=
    setIntegral_mono_on (hr1.mul_const D) (hi.mono_set (Ioo_subset_Ioo_right hT1))
      measurableSet_Ioo hpt
  rw [integral_mul_const, hint1] at hcomp
  calc D / α = 1 / α * D := by ring
    _ ≤ _ := hcomp.trans hmono

/-! ### the imaginary part of the Hankel integral -/

lemma Dr_re_im (α x r : ℝ) : (Dr α x r).re = (r ^ α) ^ 2 - x ^ 2 ∧
    (Dr α x r).im = 2 * x * r ^ α * Real.cos (π * α) := by
  unfold Dr
  constructor <;> simp [sq, Complex.mul_re, Complex.mul_im, -Complex.ofReal_cos] <;> ring

lemma normSq_Dr (α x r : ℝ) : Complex.normSq (Dr α x r) = Qc α x (Real.cos (π * α)) r := by
  rw [Complex.normSq_apply, (Dr_re_im α x r).1, (Dr_re_im α x r).2]; unfold Qc; ring

/-- the complex Hankel integrand -/
noncomputable def Fh (α x r : ℝ) : ℂ :=
  ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) / Dr α x r)

lemma im_Fh (α x r : ℝ) (hQ : 0 < Qc α x (Real.cos (π * α)) r) :
    (Fh α x r).im = x * gI α x (Real.cos (π * α)) r := by
  unfold Fh gI
  rw [Complex.im_ofReal_mul, Complex.div_im, normSq_Dr, (Dr_re_im α x r).1]
  simp only
  field_simp
  ring

lemma integrable_Fh {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (hc : Real.cos (π * α) ≠ 0)
    (hc1 : Real.cos (π * α) ^ 2 < 1) : IntegrableOn (Fh α x) (Ioi 0) := by
  set c := Real.cos (π * α)
  set K := 2 * |c| * Real.sqrt (1 - c ^ 2) * x ^ 2
  have hK : 0 < K := by
    have : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.2 (by linarith)
    have : 0 < |c| := abs_pos.2 hc
    positivity
  have hK2 : ∀ r, K ^ 2 ≤ Qc α x c r := fun r => by
    have : K ^ 2 = 4 * c ^ 2 * (1 - c ^ 2) * x ^ 4 := by
      simp only [K]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), sq_abs]; ring
    rw [this]; exact Qc_lower α x c r
  have hint : IntegrableOn (fun r : ℝ => x / K * (r ^ (α - 1) * Real.exp (-(1 * r)))) (Ioi 0) :=
    (PaperVerify.Fractional.integrableOn_rpow_mul_exp_neg (q := α - 1) (s := 1) (by linarith)
      one_pos).const_mul (x / K)
  have hmeas : Measurable (Fh α x) := by
    unfold Fh Dr; fun_prop
  refine hint.mono' hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => ?_)
  have hr' : (0:ℝ) < r := hr
  have hDn : K ≤ ‖Dr α x r‖ := by
    have h1 : ‖Dr α x r‖ ^ 2 = Qc α x c r := by
      rw [← Complex.normSq_eq_norm_sq, normSq_Dr]
    have h2 := hK2 r
    have h3 := norm_nonneg (Dr α x r)
    nlinarith
  unfold Fh
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), norm_div,
    norm_zix hx, one_mul]
  have : x / ‖Dr α x r‖ ≤ x / K := div_le_div_of_nonneg_left hx.le hK hDn
  have h0 : 0 ≤ Real.exp (-r) * r ^ (α - 1) := by positivity
  calc Real.exp (-r) * r ^ (α - 1) * (x / ‖Dr α x r‖) ≤ Real.exp (-r) * r ^ (α - 1) * (x / K) :=
        mul_le_mul_of_nonneg_left this h0
    _ = _ := by ring

theorem im_hankel_int {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (hc : Real.cos (π * α) ≠ 0)
    (hc1 : Real.cos (π * α) ^ 2 < 1) :
    (∫ r in Ioi (0:ℝ), Fh α x r).im = x * ∫ r in Ioi 0, gI α x (Real.cos (π * α)) r := by
  have hI := integral_im (integrable_Fh hα hx hc hc1)
  simp only [RCLike.im_eq_complex_im] at hI
  rw [← hI, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun r _ => im_Fh α x r (Qc_pos hx hc hc1 r)

lemma im_wexp (α x : ℝ) : (wexp α x).im = -(x ^ (1 / α) * Real.sin (π / (2 * α))) := by
  unfold wexp
  rw [Complex.im_ofReal_mul, show (-(π / (2 * α)) * Complex.I : ℂ) = ((-(π / (2 * α)) : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

/-- `Im E_α(-ix) = α⁻¹ e^{Re w} sin(Im w) - (sin πα/π) x J` -/
theorem im_ml {α x : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hx : 0 < x) :
    (PaperVerify.Fractional.mittagLeffler α 1 (zc x)).im =
      1 / α * (Real.exp (x ^ (1 / α) * Real.cos (π / (2 * α))) *
        Real.sin (-(x ^ (1 / α) * Real.sin (π / (2 * α))))) -
      Real.sin (π * α) / π * (x * ∫ r in Ioi 0, gI α x (Real.cos (π * α)) r) := by
  have hc : Real.cos (π * α) ≠ 0 := (by linarith [cos_neg_of hα hα1] : Real.cos (π * α) < 0).ne
  have hs := sin_pos_of hα hα1
  have hc1 : Real.cos (π * α) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq (π * α)]
  have h := hankel_rep hα hα1 hx
  simp only [zc]
  rw [h]
  have e1 : (1 / α : ℂ) = ((1 / α : ℝ) : ℂ) := by push_cast; ring
  have hF : (∫ r in Ioi (0:ℝ), ((Real.exp (-r) * r ^ (α - 1) : ℝ) : ℂ) * ((⟨0, -x⟩ : ℂ) / Dr α x r)) =
      ∫ r in Ioi (0:ℝ), Fh α x r := rfl
  rw [hF, e1, Complex.add_im, Complex.im_ofReal_mul, neg_mul, Complex.neg_im, Complex.im_ofReal_mul,
    im_hankel_int (by linarith) hx hc hc1, Complex.exp_im, re_wexp, im_wexp]
  ring

/-! ### numerics and the conclusion -/

lemma num_exp_t {t : ℝ} (ht : 6.28 ≤ t) : Real.exp (-(0.86 * t)) * t ≤ 0.0405 := by
  have he1 := Real.exp_one_gt_d9
  have h1 : 0.3 * t ≤ Real.exp (0.3 * t - 1) := by linarith [Real.add_one_le_exp (0.3 * t - 1)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h05 : 1.5168 ≤ Real.exp 0.5168 := by linarith [Real.add_one_le_exp 0.5168]
  have hbig : 82.7 ≤ Real.exp 4.5168 := by
    rw [show (4.5168:ℝ) = 3 + 0.5168 + 1 by norm_num, Real.exp_add, Real.exp_add, h3]
    have : (2.7182818283:ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he1.le 3
    have h20 : (20.08:ℝ) ≤ Real.exp 1 ^ 3 := le_trans (by norm_num) this
    calc (82.7:ℝ) ≤ 20.08 * 1.5168 * 2.7182818283 := by norm_num
      _ ≤ Real.exp 1 ^ 3 * Real.exp 0.5168 * Real.exp 1 := by
          apply mul_le_mul (mul_le_mul h20 h05 (by norm_num) (by positivity)) he1.le (by norm_num)
            (by positivity)
  have hsmall : Real.exp (-(0.56 * t) - 1) ≤ 1 / 82.7 := by
    have : Real.exp (-(0.56 * t) - 1) ≤ Real.exp (-4.5168) := Real.exp_le_exp.2 (by linarith)
    refine this.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hbig
  have hpos := Real.exp_pos (-(0.86 * t))
  calc Real.exp (-(0.86 * t)) * t ≤ Real.exp (-(0.86 * t)) * (Real.exp (0.3 * t - 1) / 0.3) := by
        apply mul_le_mul_of_nonneg_left _ hpos.le; rw [le_div_iff₀ (by norm_num)]; linarith
    _ = Real.exp (-(0.56 * t) - 1) / 0.3 := by
        rw [← mul_div_assoc, ← Real.exp_add]; ring_nf
    _ ≤ 1 / 82.7 / 0.3 := by gcongr
    _ ≤ 0.0405 := by norm_num

lemma num_rat {x : ℝ} (hx : 0 < x) (hx2 : 6.28 ≤ x ^ 2) :
    1 / (2 * x) ≤ x * ((x ^ 2 - 1) / (x ^ 2 + 1) ^ 2) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (x ^ 2 - 2)]

lemma num_e {t : ℝ} (ht : 6.28 ≤ t) : 0.342 ≤ Real.exp (-1) - Real.exp (-(t ^ 2)) := by
  have he1 := Real.exp_one_lt_d9
  have a : 0.3678 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos 1)]; nlinarith
  have b : Real.exp (-(t ^ 2)) ≤ 1 / 40 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [Real.add_one_le_exp (t ^ 2)]
  linarith

lemma theta_bounds {α : ℝ} (hα : 1 / 2 < α) (hα35 : α ≤ 3 / 5) :
    0 ≤ Real.sin (π / (2 * α)) ∧ Real.sin (π / (2 * α)) ≤ 1 / 2 ∧ Real.cos (π / (2 * α)) ≤ -0.86 := by
  have hp := Real.pi_pos
  set θ := π / (2 * α)
  have hθ1 : θ < π := by
    simp only [θ]; rw [div_lt_iff₀ (by linarith)]; nlinarith
  have hθ0 : 5 * π / 6 ≤ θ := by
    simp only [θ]; rw [le_div_iff₀ (by linarith)]; nlinarith
  have hs : Real.sin θ = Real.sin (π - θ) := (Real.sin_pi_sub θ).symm
  have hc : Real.cos θ = -Real.cos (π - θ) := by rw [Real.cos_pi_sub]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hs]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  · rw [hs, ← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  · rw [hc]
    have : Real.cos (π / 6) ≤ Real.cos (π - θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
    rw [Real.cos_pi_div_six] at this
    have : (1.72:ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith

lemma sin_pa_bound {α : ℝ} (hα : 1 / 2 < α) (hα35 : α ≤ 3 / 5) : 0.8 ≤ Real.sin (π * α) := by
  have hp := Real.pi_pos
  rw [← Real.sin_pi_sub]
  have h := Real.mul_le_sin (x := π - π * α) (by nlinarith) (by nlinarith)
  have : 2 / π * (π - π * α) = 2 * (1 - α) := by field_simp
  linarith

/-- **`Im E_α(-ix) < 0`** for `1/2 < α ≤ 3/5`, `x > 0`. -/
theorem im_ml_neg {α x : ℝ} (hα : 1 / 2 < α) (hα35 : α ≤ 3 / 5) (hx : 0 < x) :
    (PaperVerify.Fractional.mittagLeffler α 1 (zc x)).im < 0 := by
  have hα1 : α < 1 := by linarith
  have hα0 : 0 < α := by linarith
  have hp := Real.pi_pos
  have hc : Real.cos (π * α) ≠ 0 := (by linarith [cos_neg_of hα hα1] : Real.cos (π * α) < 0).ne
  have hs := sin_pos_of hα hα1
  have hc1 : Real.cos (π * α) ^ 2 < 1 := by nlinarith [Real.sin_sq_add_cos_sq (π * α)]
  rw [im_ml hα hα1 hx]
  set t := x ^ (1 / α) with ht_def
  set J := ∫ r in Ioi 0, gI α x (Real.cos (π * α)) r
  have hJ : 0 < J := J_pos hα0 hx hc hc1
  obtain ⟨hθ0, hθ1, hθc⟩ := theta_bounds hα hα35
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx _
  have hB : 0 < Real.sin (π * α) / π * (x * J) := by positivity
  rcases le_or_gt t (2 * π) with hsm | hbig
  · -- `t sin(π/2α) ≤ π`
    have h1 : 0 ≤ t * Real.sin (π / (2 * α)) := mul_nonneg ht0.le hθ0
    have h2 : t * Real.sin (π / (2 * α)) ≤ π := by nlinarith
    have hsin : Real.sin (-(t * Real.sin (π / (2 * α)))) ≤ 0 := by
      rw [Real.sin_neg]; linarith [Real.sin_nonneg_of_nonneg_of_le_pi h1 h2]
    have : 1 / α * (Real.exp (t * Real.cos (π / (2 * α))) *
        Real.sin (-(t * Real.sin (π / (2 * α))))) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsin
    linarith
  · -- `t > 2π`
    have hpi := Real.pi_gt_d2
    have hpi' := Real.pi_lt_d2
    have ht628 : 6.28 ≤ t := by linarith
    have hxt : x = t ^ α := by
      simp only [t]; rw [← Real.rpow_mul hx.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have ht1 : 1 < t := by linarith
    have hx1 : 1 < x := by rw [hxt]; exact Real.one_lt_rpow ht1 hα0
    have hxle : x ≤ t := by
      rw [hxt]; calc t ^ α ≤ t ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le hα1.le
        _ = t := Real.rpow_one t
    have hx2 : 6.28 ≤ x ^ 2 := by
      have : t ≤ x ^ 2 := by
        rw [hxt, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        calc t = t ^ (1:ℝ) := (Real.rpow_one t).symm
          _ ≤ t ^ (α * ((2:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le ht1.le (by push_cast; linarith)
      linarith
    have hJl := J_lower hα0 hx1 hc hc1 ht1.le
    rw [← ht_def] at hJl
    have hrat := num_rat hx hx2
    have hee := num_e ht628
    have hnum := num_exp_t ht628
    have hs8 := sin_pa_bound hα hα35
    -- the exponential term
    have hA : 1 / α * (Real.exp (t * Real.cos (π / (2 * α))) *
        Real.sin (-(t * Real.sin (π / (2 * α))))) ≤ 1 / α * Real.exp (-(0.86 * t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have e1 : Real.exp (t * Real.cos (π / (2 * α))) ≤ Real.exp (-(0.86 * t)) :=
        Real.exp_le_exp.2 (by nlinarith)
      have e2 := Real.sin_le_one (-(t * Real.sin (π / (2 * α))))
      have e3 := Real.exp_pos (t * Real.cos (π / (2 * α)))
      nlinarith
    -- the integral term
    have hrat0 : 0 ≤ (x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 := by
      have : 0 ≤ x ^ 2 - 1 := by nlinarith
      positivity
    have hBl : 1 / α * (0.04354 / t) ≤ Real.sin (π * α) / π * (x * J) := by
      have k1 : x * ((x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 * (Real.exp (-1) - Real.exp (-(t ^ 2))) / α) ≤
          x * J := mul_le_mul_of_nonneg_left hJl hx.le
      have k2 : 1 / (2 * t) ≤ 1 / (2 * x) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have k3 : 1 / (2 * t) * 0.342 / α ≤
          x * ((x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 * (Real.exp (-1) - Real.exp (-(t ^ 2))) / α) := by
        rw [show x * ((x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 * (Real.exp (-1) - Real.exp (-(t ^ 2))) / α) =
          x * ((x ^ 2 - 1) / (x ^ 2 + 1) ^ 2) * (Real.exp (-1) - Real.exp (-(t ^ 2))) / α by ring]
        apply div_le_div_of_nonneg_right _ hα0.le
        exact mul_le_mul (k2.trans hrat) hee (by norm_num) (by positivity)
      have k4 : 0.8 / π * (1 / (2 * t) * 0.342 / α) ≤ Real.sin (π * α) / π * (x * J) := by
        apply mul_le_mul (div_le_div_of_nonneg_right hs8 hp.le) (k3.trans k1) (by positivity)
          (by positivity)
      calc 1 / α * (0.04354 / t) ≤ 0.8 / π * (1 / (2 * t) * 0.342 / α) := by
            rw [show 0.8 / π * (1 / (2 * t) * 0.342 / α) = 1 / α * (0.1368 / (π * t)) by
              field_simp; ring]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_div_iff₀ ht0 (by positivity)]
            have := mul_lt_mul_of_pos_right Real.pi_lt_d4 ht0
            nlinarith
        _ ≤ _ := k4
    have hfin : 1 / α * Real.exp (-(0.86 * t)) < 1 / α * (0.04354 / t) := by
      apply mul_lt_mul_of_pos_left _ (by positivity)
      rw [lt_div_iff₀ ht0]; linarith
    linarith

/-- **[CEMY, Prop. 2.5(i)] for `1/2 < α ≤ 3/5`** -/
theorem cemy_mid {α x : ℝ} (hα : 1 / 2 < α) (hα35 : α ≤ 3 / 5) (hx : 0 < x) : ¬ Zml α x := by
  intro h
  unfold Zml at h
  have := im_ml_neg hα hα35 hx
  rw [h, Complex.zero_im] at this
  exact lt_irrefl _ this

/-- **[CEMY, Prop. 2.5(i)]**: no zeros of `E_α(-ix)`, `x > 0`, for `0 < α ≤ 3/5`. -/
theorem cemy {α x : ℝ} (hα : 0 < α) (hα35 : α ≤ 3 / 5) (hx : 0 < x) : ¬ Zml α x := by
  rcases le_or_gt α (1 / 2) with h | h
  · exact cemy_small hα h
  · exact cemy_mid h hα35 hx

/-- **thm:main** with the [CEMY] input proved: only prop:cap remains as hypothesis. -/
theorem thm_main_noCEMY {capα capx : ℕ → ℝ}
    (hcapa : ∀ α x, 3 / 5 ≤ α → α < 1 → 0 < x → x ≤ 3 → ¬ Zml α x)
    (hcapb : ∀ α x, 3 / 5 ≤ α → α < 1 → 3 ≤ x → Zml α x → sIdx α x ≤ 400 →
      1 ≤ sIdx α x ∧ α = capα (sIdx α x) ∧ x = capx (sIdx α x))
    (hzcap : ∀ k, 1 ≤ k → k ≤ 400 → Zml (capα k) (capx k))
    (hmcap : ∀ k, 1 ≤ k → k < 400 → capα k < capα (k + 1))
    (hjoin : capα 400 < αT 401) :
    let αs := fun k => if k ≤ 400 then capα k else αT k
    let xs := fun k => if k ≤ 400 then capx k else xT k
    (∀ α x, 0 < α → α < 1 → 0 < x → (Zml α x ↔ ∃ k, 1 ≤ k ∧ α = αs k ∧ x = xs k)) ∧
      ∀ k, 1 ≤ k → αs k < αs (k + 1) :=
  thm_main (fun α x hα hα35 hx => cemy hα hα35 hx) hcapa hcapb hzcap hmcap hjoin

end PaperVerify.MLTail
