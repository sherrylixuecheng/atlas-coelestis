import Coelestis.ChemicalEngineering.GraetzGreenOperator

/-!
# CE-10 · Completeness of the Graetz modes in `L²(0,1)`

Theory. Let `w(r) = r (1 − r²)`. The Graetz eigenfunctions are the regular modes `R_q`
(`graetzMode q`) with `R_q(1) = 0` (`graetzSeries q 1 = 0`). Under the isometry `R ↦ √w · R` from
the weighted space `L²(w)` onto `L²(0,1)` they are the vectors `graetzSymMode q`, eigenvectors of
the compact symmetric operator `graetzOp` (`GraetzGreenOperator`). Completeness says their span
is dense in `L²(0,1)`, that is, the Graetz modes are complete in `L²(w)`.

Setting and assumptions. `HL = L²(0,1)` with Lebesgue measure; no hypotheses beyond those stated
on each theorem. Physical content: every inlet profile of finite weighted energy is a convergent
`L²` superposition of Graetz modes.

Results.
* `graetz_logKernel_inverts`: for `Φ ∈ C^∞` with `Φ(1) = 0` and `x ∈ (0,1]`,
  `∫₀¹ (−log max(x,y)) · (−(y Φ'(y))') dy = Φ(x)` (two integrations by parts).
* `graetzOp_injective`: `graetzOp f = 0 → f = 0`. Every `√w · Φ` with `Φ ∈ C_c^∞(0,1)` lies in
  the range (`graetzOp_testVec`); symmetry and Mathlib's fundamental lemma of the calculus of
  variations (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`) finish.
* `graetz_mode_volterra`: `R_q(x) = 1 + q ∫₀ˣ w(s) log(s/x) R_q(s) ds` for `x > 0`.
* `graetzOp_eigenvector_mode` (axis uniqueness): an eigenvector with eigenvalue `μ ≠ 0` is
  `c · √w R_{1/μ}`, and `c · R_{1/μ}(1) = 0`. The eigen-equation becomes the same Volterra
  equation from the axis; the difference is bounded by `M (x/|μ|)ⁿ / n!` for every `n`.
* `graetz_modes_complete`, `graetz_modes_dense`: the span of `{√w R_q : R_q(1) = 0}` has trivial
  orthogonal complement and is dense (spectral theorem `graetzOp_eigenspaces_dense` plus the two
  facts above).

Not covered here. Infinitely many eigenvalues, the expansion of the temperature field in this
`L²` sense and its inlet limit are proved downstream in `GraetzInletLimit`.

Catalogue: CE-10 (propositions CE-10.24 – CE-10.28).
-/

namespace Coelestis.ChemicalEngineering

open MeasureTheory Set Filter Topology SturmLiouville
open scoped ContDiff Interval

/-- The source `−(y Φ'(y))'` whose logarithmic potential is `Φ`. -/
noncomputable def graetzTestSource (Φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  -(deriv Φ y + y * deriv (deriv Φ) y)

/-- **The logarithmic kernel inverts `−(y Φ')'`.** -/
theorem graetz_logKernel_inverts {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (h1 : Φ 1 = 0) {x : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..1, graetzLogKernel x y * graetzTestSource Φ y) = Φ x := by
  obtain ⟨hd0, hΦ1⟩ := contDiff_infty_iff_deriv.mp hΦ
  obtain ⟨hd1, hΦ2⟩ := contDiff_infty_iff_deriv.mp hΦ1
  set D := deriv Φ
  set D2 := deriv D
  have hD2c : Continuous D2 := hΦ2.continuous
  have hP : ∀ y, HasDerivAt (fun y => y * D y) (D y + y * D2 y) y := fun y => by
    have := (hasDerivAt_id' y).mul (hd1 y).hasDerivAt
    convert this using 1
    · ring
  have hPc : Continuous fun y => D y + y * D2 y := hd1.continuous.add (continuous_id.mul hD2c)
  have hkc : Continuous (graetzLogKernel x) := graetzLogKernel_continuous hx.1
  have hint : Continuous fun y => graetzLogKernel x y * graetzTestSource Φ y :=
    hkc.mul hPc.neg
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
    (hint.intervalIntegrable _ _) (hint.intervalIntegrable _ _)]
  have e1 : (∫ y in (0 : ℝ)..x, graetzLogKernel x y * graetzTestSource Φ y) =
      Real.log x * (x * D x) := by
    have hc : (∫ y in (0 : ℝ)..x, graetzLogKernel x y * graetzTestSource Φ y) =
        ∫ y in (0 : ℝ)..x, Real.log x * (D y + y * D2 y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx.1.le] at hy
      simp only [graetzLogKernel, graetzTestSource, max_eq_left hy.2]
      ring
    rw [hc, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hP y)
        (hPc.intervalIntegrable _ _)]
    ring
  have e2 : (∫ y in x..(1 : ℝ), graetzLogKernel x y * graetzTestSource Φ y) =
      Φ x - Real.log x * (x * D x) := by
    have hc : (∫ y in x..(1 : ℝ), graetzLogKernel x y * graetzTestSource Φ y) =
        ∫ y in x..(1 : ℝ), Real.log y * (D y + y * D2 y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hx.2] at hy
      simp only [graetzLogKernel, graetzTestSource, max_eq_right hy.1]
      ring
    have hQ : ∀ y ∈ uIcc x 1, HasDerivAt (fun y => Real.log y * (y * D y) - Φ y)
        (Real.log y * (D y + y * D2 y)) y := by
      intro y hy
      rw [uIcc_of_le hx.2] at hy
      have hy0 : 0 < y := lt_of_lt_of_le hx.1 hy.1
      have := ((Real.hasDerivAt_log hy0.ne').mul (hP y)).sub (hd0 y).hasDerivAt
      convert this using 1
      field_simp
      ring
    have hQc : ContinuousOn (fun y => Real.log y * (D y + y * D2 y)) (uIcc x 1) := by
      refine (Real.continuousOn_log.mono ?_).mul hPc.continuousOn
      intro y hy
      rw [uIcc_of_le hx.2] at hy
      exact (lt_of_lt_of_le hx.1 hy.1).ne'
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hQ (hQc.intervalIntegrable)]
    simp [h1]
  rw [e1, e2]
  ring

/-! ### Injectivity of the Green operator -/

private theorem weight_pos_of_mem {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < Real.sqrt (graetzRadialWeight y) := by
  apply Real.sqrt_pos.mpr
  unfold graetzRadialWeight
  exact mul_pos hy.1 (by nlinarith [hy.1, hy.2])

private theorem sqrt_weight_le_one {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (graetzRadialWeight y) ≤ 1 := by
  rw [Real.sqrt_le_one]
  unfold graetzRadialWeight
  nlinarith [hy.1, hy.2, sq_nonneg y, mul_nonneg hy.1 (sq_nonneg y)]

private theorem testSource_continuous {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) :
    Continuous (graetzTestSource Φ) := by
  obtain ⟨-, hΦ1⟩ := contDiff_infty_iff_deriv.mp hΦ
  obtain ⟨hd1, hΦ2⟩ := contDiff_infty_iff_deriv.mp hΦ1
  exact (hd1.continuous.add (continuous_id.mul hΦ2.continuous)).neg

private theorem testSource_eventually_zero {Φ : ℝ → ℝ} {y : ℝ} (hy : y ∉ tsupport Φ) :
    graetzTestSource Φ =ᶠ[𝓝 y] 0 := by
  have h1 : y ∉ tsupport (deriv Φ) := fun h => hy (tsupport_deriv_subset h)
  have h2 : y ∉ tsupport (deriv (deriv Φ)) := fun h => h1 (tsupport_deriv_subset h)
  rw [notMem_tsupport_iff_eventuallyEq] at h1 h2
  filter_upwards [h1, h2] with z hz1 hz2
  simp only [graetzTestSource, Pi.zero_apply] at hz1 hz2 ⊢
  rw [hz1, hz2]; ring

/-- The test vector `−(y Φ')' / √w`. -/
noncomputable def graetzTestVecFun (Φ : ℝ → ℝ) (y : ℝ) : ℝ :=
  graetzTestSource Φ y / Real.sqrt (graetzRadialWeight y)

theorem graetzTestVecFun_continuous {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
    (hsub : tsupport Φ ⊆ Ioo (0 : ℝ) 1) : Continuous (graetzTestVecFun Φ) := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ tsupport Φ
  · exact (testSource_continuous hΦ).continuousAt.div
      graetzRadialWeight_continuous.sqrt.continuousAt (weight_pos_of_mem (hsub hy)).ne'
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [testSource_eventually_zero hy] with z hz
    simp only [graetzTestVecFun, Pi.zero_apply] at hz ⊢
    rw [hz, zero_div]

theorem graetzTestVecFun_hasCompactSupport {Φ : ℝ → ℝ} (hc : HasCompactSupport Φ) :
    HasCompactSupport (graetzTestVecFun Φ) := by
  refine hc.mono' fun y hy => ?_
  by_contra hn
  apply hy
  have := (testSource_eventually_zero hn).eq_of_nhds
  simp only [graetzTestVecFun, Pi.zero_apply] at this ⊢
  rw [this, zero_div]

/-- The test vector as an element of `L²(0,1)`. -/
noncomputable def graetzTestVec {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ Ioo (0 : ℝ) 1) : HL :=
  ((graetzTestVecFun_continuous hΦ hsub).memLp_of_hasCompactSupport (graetzTestVecFun_hasCompactSupport hc)).toLp

/-- **`graetzOp (−(yΦ')'/√w) = √w · Φ`** for `Φ ∈ C_c^∞(0,1)`. -/
theorem graetzOp_testVec {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hc : HasCompactSupport Φ)
    (hsub : tsupport Φ ⊆ Ioo (0 : ℝ) 1) :
    (graetzOp (graetzTestVec hΦ hc hsub) : ℝ → ℝ) =ᵐ[vol01]
      fun x => Real.sqrt (graetzRadialWeight x) * Φ x := by
  have hcoe : (graetzTestVec hΦ hc hsub : ℝ → ℝ) =ᵐ[vol01] graetzTestVecFun Φ :=
    MemLp.coeFn_toLp _
  have h1 : Φ 1 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsub h).2.false
  filter_upwards [graetzOp_ae (graetzTestVec hΦ hc hsub), ae_restrict_mem measurableSet_Ioo]
    with x hx hxI
  rw [hx]
  have hint : ∫ y, graetzSymKernel x y * (graetzTestVec hΦ hc hsub : ℝ → ℝ) y ∂vol01 =
      ∫ y, Real.sqrt (graetzRadialWeight x) * (graetzLogKernel x y * graetzTestSource Φ y)
        ∂vol01 := by
    refine integral_congr_ae ?_
    filter_upwards [hcoe, ae_restrict_mem measurableSet_Ioo] with y hy hyI
    rw [hy]
    have hne := (weight_pos_of_mem hyI).ne'
    simp only [graetzSymKernel, graetzTestVecFun]
    field_simp
  rw [hint, integral_const_mul, integral_vol01,
    graetz_logKernel_inverts hΦ h1 ⟨hxI.1, hxI.2.le⟩]

/-- **The Graetz Green operator is injective.** -/
theorem graetzOp_injective {f : HL} (hf : graetzOp f = 0) : f = 0 := by
  set F : ℝ → ℝ := fun x => Real.sqrt (graetzRadialWeight x) * f x with hF
  have hFint : Integrable F vol01 :=
    (integrable_HL f).bdd_mul graetzRadialWeight_continuous.sqrt.aestronglyMeasurable
      ((ae_mem_Icc).mono fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact sqrt_weight_le_one hy)
  have key : ∀ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ Ioo 0 1 →
      ∫ x, Φ x • F x ∂vol01 = 0 := by
    intro Φ hΦ hc hsub
    have hsym := graetzOp_symm (graetzTestVec hΦ hc hsub) f
    rw [hf, inner_zero_right, L2.inner_def] at hsym
    rw [← hsym]
    refine integral_congr_ae ?_
    filter_upwards [graetzOp_testVec hΦ hc hsub] with x hx
    rw [hx]
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, hF]
    ring
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    hFint.integrableOn.locallyIntegrableOn key
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [Pi.zero_apply]
  have := hx hxI
  simp only [hF] at this
  exact (mul_eq_zero.mp this).resolve_left (weight_pos_of_mem hxI).ne'

/-! ### The Volterra form from the axis -/

/-- The Volterra kernel `w(s) · log(s/x)`, written as `(1 − s²)(s log s − s log x)` so that it is
continuous in `s` on all of `ℝ`. -/
noncomputable def graetzVolterraKernel (x s : ℝ) : ℝ :=
  (1 - s ^ 2) * (s * Real.log s - s * Real.log x)

theorem graetzVolterraKernel_continuous (x : ℝ) : Continuous (graetzVolterraKernel x) := by
  unfold graetzVolterraKernel
  exact (by fun_prop : Continuous fun s : ℝ => 1 - s ^ 2).mul
    (Real.continuous_mul_log.sub (continuous_id.mul continuous_const))

/-- `|w(s) log(s/x)| ≤ x` for `0 ≤ s ≤ x ≤ 1`. -/
theorem graetzVolterraKernel_abs_le {x s : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hs : s ∈ Icc 0 x) :
    |graetzVolterraKernel x s| ≤ x := by
  unfold graetzVolterraKernel
  rcases hs.1.eq_or_lt with h0 | hpos
  · subst h0; simp; exact hx.le
  have hs1 : s ≤ 1 := hs.2.trans hx1
  have ht : 0 < s / x := div_pos hpos hx
  have ht1 : s / x ≤ 1 := (div_le_one hx).mpr hs.2
  have hlog := Real.abs_log_mul_self_lt (s / x) ht ht1
  have e : s * Real.log s - s * Real.log x = x * (Real.log (s / x) * (s / x)) := by
    rw [Real.log_div hpos.ne' hx.ne']; field_simp
  rw [e, abs_mul, abs_mul, abs_of_pos hx]
  have h1 : |1 - s ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
  calc |1 - s ^ 2| * (x * |Real.log (s / x) * (s / x)|) ≤ 1 * (x * 1) := by
        apply mul_le_mul h1 (mul_le_mul_of_nonneg_left hlog.le hx.le) (by positivity) zero_le_one
    _ = x := by ring

/-- **Volterra form of the regular mode**: `R_q(x) = 1 + q ∫₀ˣ w(s) log(s/x) R_q(s) ds`
for `x > 0`. -/
theorem graetz_mode_volterra (q : ℝ) {x : ℝ} (hx : 0 < x) :
    graetzMode q x = 1 + q * ∫ s in (0 : ℝ)..x, graetzVolterraKernel x s * graetzMode q s := by
  have hR := graetzMode_continuous q
  have hw := graetzRadialWeight_continuous
  set A : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, graetzRadialWeight s * graetzMode q s with hA
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (1 - s ^ 2) * (s * Real.log s) * graetzMode q s
    with hI
  have hwR : Continuous fun s => graetzRadialWeight s * graetzMode q s := hw.mul hR
  have hIc : Continuous fun s => (1 - s ^ 2) * (s * Real.log s) * graetzMode q s :=
    ((by fun_prop : Continuous fun s : ℝ => 1 - s ^ 2).mul Real.continuous_mul_log).mul hR
  have hAd : ∀ t, HasDerivAt A (graetzRadialWeight t * graetzMode q t) t :=
    fun t => (hwR.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hId : ∀ t, HasDerivAt I ((1 - t ^ 2) * (t * Real.log t) * graetzMode q t) t :=
    fun t => (hIc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hflux : ∀ t, graetzModeFlux q t = -q * A t := by
    intro t
    have hc : Continuous fun s => -q * (s * (1 - s ^ 2)) * graetzMode q s :=
      (continuous_const.mul (by fun_prop : Continuous fun s : ℝ => s * (1 - s ^ 2))).mul hR
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => graetzModeFlux_hasDerivAt q s) (hc.intervalIntegrable 0 t)
    rw [graetzModeFlux_zero, sub_zero] at h
    rw [← h, hA, ← intervalIntegral.integral_const_mul]
    congr 1; ext s; unfold graetzRadialWeight; ring
  -- the kernel integral splits
  have hsplit : ∀ t, (∫ s in (0 : ℝ)..t, graetzVolterraKernel t s * graetzMode q s) =
      I t - Real.log t * A t := by
    intro t
    simp only [hI, hA]
    have hc2 : Continuous fun s => Real.log t * (graetzRadialWeight s * graetzMode q s) :=
      continuous_const.mul hwR
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (hIc.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
    congr 1; ext s; unfold graetzVolterraKernel graetzRadialWeight; ring
  set h : ℝ → ℝ := fun t => graetzMode q t - 1 - q * (I t - Real.log t * A t) with hh
  -- zero derivative on `(0, ∞)`
  have hder : ∀ t, 0 < t → HasDerivAt h 0 t := by
    intro t ht
    have hd := ((graetzMode_hasDerivAt q t).sub_const 1).sub
      (((hId t).sub ((Real.hasDerivAt_log ht.ne').mul (hAd t))).const_mul q)
    convert hd using 1
    have e : graetzModeSlope q t = -q * A t / t := by
      rw [← hflux]; rw [graetzModeFlux_eq]; field_simp
    rw [e]; unfold graetzRadialWeight; field_simp; ring
  -- `h → 0` at the axis
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hwR.continuousOn
  have hAbound : ∀ a ∈ Ioc (0 : ℝ) 1, |A a| ≤ C * a := by
    intro a ha
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := a) (C := C)
      (f := fun s => graetzRadialWeight s * graetzMode q s) (fun s hs => by
        rw [uIoc_of_le ha.1.le] at hs
        exact hC s ⟨hs.1.le, hs.2.trans ha.2⟩)
    simpa [abs_of_pos ha.1] using this
  have hlim : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t => graetzMode q t - 1 - q * I t) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun t => graetzMode q t - 1 - q * I t :=
        (hR.sub continuous_const).sub (continuous_const.mul
          (continuous_iff_continuousAt.mpr fun t => (hId t).continuousAt))
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa [graetzMode_zero, hI] using this
    have h2 : Tendsto (fun t => q * (Real.log t * A t)) (𝓝[>] 0) (𝓝 0) := by
      have hb : Tendsto (fun t => |q| * (|C| * |t * Real.log t|)) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun t => |q| * (|C| * |t * Real.log t|) :=
          continuous_const.mul (continuous_const.mul Real.continuous_mul_log.abs)
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using this
      refine squeeze_zero_norm' ?_ hb
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hA' := hAbound t ⟨ht.1, ht.2.le⟩
      have hCt : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht.1.le
      calc |q| * (|Real.log t| * |A t|) ≤ |q| * (|Real.log t| * (|C| * t)) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_left (hA'.trans hCt) (abs_nonneg _)
        _ = |q| * (|C| * |t * Real.log t|) := by
            rw [abs_mul t, abs_of_pos ht.1]; ring
    have := h1.add h2
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards with t
    simp only [hh]; ring
  -- constancy on `(0, x]`
  have hconst : ∀ a ∈ Ioo (0 : ℝ) x, h a = h x := by
    intro a ha
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_eq_slope h (fun _ => 0) ha.2
      (fun t ht => (hder t (lt_of_lt_of_le ha.1 ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hder t (ha.1.trans ht.1))
    have hne : x - a ≠ 0 := sub_ne_zero.mpr ha.2.ne'
    field_simp at hc
    linarith
  have hx0 : h x = 0 := by
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), h t = h x := by
      filter_upwards [Ioo_mem_nhdsGT hx] with t ht using hconst t ht
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)) hlim
  rw [hsplit]
  simp only [hh] at hx0
  linarith

/-! ### Eigenvectors are regular modes (axis uniqueness) -/

private theorem abs_log_mul_sqrt_le {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    |Real.log m| * Real.sqrt m ≤ 2 := by
  have h := Real.abs_log_mul_self_lt (Real.sqrt m) (Real.sqrt_pos.mpr hm)
    (Real.sqrt_le_one.mpr hm1)
  rw [Real.log_sqrt hm.le, abs_mul, abs_div, abs_two, abs_of_nonneg (Real.sqrt_nonneg _)] at h
  have e : |Real.log m| * Real.sqrt m = 2 * (|Real.log m| / 2 * Real.sqrt m) := by ring
  linarith

private theorem sqrt_weight_le_sqrt {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Real.sqrt (graetzRadialWeight y) ≤ Real.sqrt y := by
  apply Real.sqrt_le_sqrt
  unfold graetzRadialWeight
  nlinarith [hy.1, hy.2, mul_nonneg hy.1 (sq_nonneg y)]

private theorem kernel_sqrt_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |graetzLogKernel x y| * Real.sqrt (graetzRadialWeight y) ≤ 2 := by
  unfold graetzLogKernel
  rw [abs_neg]
  have hm1 : max x y ≤ 1 := max_le hx.2 hy.2
  have h1 : Real.sqrt (graetzRadialWeight y) ≤ Real.sqrt (max x y) :=
    (sqrt_weight_le_sqrt hy).trans (Real.sqrt_le_sqrt (le_max_right _ _))
  rcases (le_trans hy.1 (le_max_right x y)).eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans (abs_log_mul_sqrt_le hpos hm1)

private theorem weight_nonneg'' {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ graetzRadialWeight r := by
  unfold graetzRadialWeight
  exact mul_nonneg hr.1 (by nlinarith [hr.1, hr.2])

private theorem log_sqrt_weight_continuousOn :
    ContinuousOn (fun y => Real.log y * Real.sqrt (graetzRadialWeight y)) (Icc 0 1) := by
  have hc : Continuous fun y : ℝ =>
      2 * (Real.sqrt y * Real.log (Real.sqrt y)) * Real.sqrt (1 - y ^ 2) :=
    (continuous_const.mul (Real.continuous_mul_log.comp Real.continuous_sqrt)).mul
      (by fun_prop : Continuous fun y : ℝ => 1 - y ^ 2).sqrt
  refine hc.continuousOn.congr fun y hy => ?_
  simp only [graetzRadialWeight]
  rw [Real.sqrt_mul hy.1, Real.log_sqrt hy.1]
  ring

/-- **Axis uniqueness: every eigenvector of `graetzOp` with nonzero eigenvalue `μ` is a multiple
of the symmetrized regular mode `√w · R_{1/μ}`, and the multiple vanishes unless `1/μ` is a
Graetz eigenvalue.** The proof rewrites the eigen-equation as a Volterra equation from the axis,
`U(x) = U(0) + (1/μ) ∫₀ˣ w(s) log(s/x) U(s) ds`, which `U(0) · R_{1/μ}` also solves
(`graetz_mode_volterra`); the difference obeys `|E(x)| ≤ M (x/|μ|)ⁿ / n!` for every `n`. -/
theorem graetzOp_eigenvector_mode {f : HL} {μ : ℝ} (hμ : μ ≠ 0) (hf : graetzOp f = μ • f) :
    ∃ c : ℝ, f = c • graetzSymMode (1 / μ) ∧ c * graetzSeries (1 / μ) 1 = 0 := by
  set l : ℝ := 1 / μ with hl
  have hl0 : l ≠ 0 := one_div_ne_zero hμ
  have hlμ : l * μ = 1 := by rw [hl]; field_simp
  set g : ℝ → ℝ := fun y => Real.sqrt (graetzRadialWeight y) * f y with hg
  have hsw : Continuous fun y => Real.sqrt (graetzRadialWeight y) :=
    graetzRadialWeight_continuous.sqrt
  have hfI : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (integrable_HL f))
  have hU01 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hgI : IntervalIntegrable g volume 0 1 := hfI.continuousOn_mul hsw.continuousOn
  have hLgI : IntervalIntegrable (fun y => Real.log y * g y) volume 0 1 := by
    have := hfI.continuousOn_mul (hU01 ▸ log_sqrt_weight_continuousOn)
    refine this.congr_ae (ae_of_all _ fun y => ?_)
    simp only [hg]; ring
  have hkgI : ∀ x, 0 < x → IntervalIntegrable (fun y => graetzLogKernel x y * g y) volume 0 1 :=
    fun x hx => hgI.continuousOn_mul (graetzLogKernel_continuous hx).continuousOn
  set U : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..1, graetzLogKernel x y * g y with hU
  -- (a) the eigen-equation pointwise
  have hfU : ∀ᵐ x ∂vol01, f x = l * (Real.sqrt (graetzRadialWeight x) * U x) := by
    filter_upwards [graetzOp_ae f, Lp.coeFn_smul μ f] with x h1 h2
    have e : (graetzOp f : ℝ → ℝ) x = μ * f x := by rw [hf, h2]; rfl
    rw [h1] at e
    have e2 : ∫ y, graetzSymKernel x y * f y ∂vol01 =
        Real.sqrt (graetzRadialWeight x) * U x := by
      simp only [hU]
      rw [← integral_vol01, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [graetzSymKernel, hg]; ring
    rw [e2] at e
    rw [e, ← mul_assoc, hlμ, one_mul]
  -- (b) the source in terms of `U`
  have hgU : ∀ᵐ y ∂vol01, g y = l * (graetzRadialWeight y * U y) := by
    filter_upwards [hfU, ae_mem_Icc] with y hy hyI
    simp only [hg]
    rw [hy]
    have hw := Real.mul_self_sqrt (weight_nonneg'' hyI)
    calc Real.sqrt (graetzRadialWeight y) * (l * (Real.sqrt (graetzRadialWeight y) * U y))
        = l * ((Real.sqrt (graetzRadialWeight y) * Real.sqrt (graetzRadialWeight y)) * U y) := by
          ring
      _ = _ := by rw [hw]
  -- (c) `U` is bounded on `(0,1]`
  set MU : ℝ := 2 * ∫ y in (0 : ℝ)..1, ‖(f : ℝ → ℝ) y‖ with hMU
  have hUb : ∀ x ∈ Icc (0 : ℝ) 1, |U x| ≤ MU := by
    intro x hx
    have := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (f := fun y => graetzLogKernel x y * g y) (g := fun y => 2 * ‖(f : ℝ → ℝ) y‖)
      (ae_of_all _ fun y hy => by
        simp only [hg, norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        have := kernel_sqrt_le hx ⟨hy.1.le, hy.2⟩
        calc |graetzLogKernel x y| * (Real.sqrt (graetzRadialWeight y) * |f y|)
            = (|graetzLogKernel x y| * Real.sqrt (graetzRadialWeight y)) * |f y| := by ring
          _ ≤ 2 * |f y| := mul_le_mul_of_nonneg_right this (abs_nonneg _))
      (hfI.norm.const_mul 2)
    rw [intervalIntegral.integral_const_mul] at this
    simpa [hU, hMU, Real.norm_eq_abs] using this
  -- (d) Volterra form of `U`
  have hU0 : U 0 = ∫ y in (0 : ℝ)..1, -(Real.log y * g y) := by
    simp only [hU]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [hU01] at hy
    simp only [graetzLogKernel, max_eq_right hy.1]; ring
  have hUvol : ∀ x ∈ Ioc (0 : ℝ) 1,
      U x = U 0 + ∫ s in (0 : ℝ)..x, (Real.log s - Real.log x) * g s := by
    intro x hx
    have hsub0 : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1.le, hU01]; exact Icc_subset_Icc le_rfl hx.2
    have hsub1 : uIcc x 1 ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.2, hU01]; exact Icc_subset_Icc hx.1.le le_rfl
    have hk := hkgI x hx.1
    have hL : IntervalIntegrable (fun y => -(Real.log y * g y)) volume 0 1 := hLgI.neg
    have eU : U x = (∫ s in (0 : ℝ)..x, -Real.log x * g s) +
        ∫ s in x..(1 : ℝ), -(Real.log s * g s) := by
      simp only [hU]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hk.mono_set hsub0)
        (hk.mono_set hsub1)]
      congr 1
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hx.1.le] at hy
        simp only [graetzLogKernel, max_eq_left hy.2]
      · refine intervalIntegral.integral_congr fun y hy => ?_
        rw [uIcc_of_le hx.2] at hy
        simp only [graetzLogKernel, max_eq_right hy.1]; ring
    have e0 : U 0 = (∫ s in (0 : ℝ)..x, -(Real.log s * g s)) +
        ∫ s in x..(1 : ℝ), -(Real.log s * g s) := by
      rw [hU0, ← intervalIntegral.integral_add_adjacent_intervals (hL.mono_set hsub0)
        (hL.mono_set hsub1)]
    have hgx : IntervalIntegrable g volume 0 x := hgI.mono_set hsub0
    have e3 : (∫ s in (0 : ℝ)..x, (Real.log s - Real.log x) * g s) =
        (∫ s in (0 : ℝ)..x, -Real.log x * g s) - ∫ s in (0 : ℝ)..x, -(Real.log s * g s) := by
      rw [← intervalIntegral.integral_sub (hgx.const_mul _) (hL.mono_set hsub0)]
      congr 1; ext s; ring
    rw [eU, e0, e3]; ring
  -- (e) substitute the source
  have hgU' : ∀ᵐ s ∂volume, s ∈ Ioo (0 : ℝ) 1 → g s = l * (graetzRadialWeight s * U s) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hgU
  have hsubst : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ᵐ s ∂volume, s ∈ Ι 0 x →
      (Real.log s - Real.log x) * g s = l * (graetzVolterraKernel x s * U s) := by
    intro x hx
    filter_upwards [hgU'] with s hs hsx
    rw [uIoc_of_le hx.1.le] at hsx
    have hw : graetzVolterraKernel x s = graetzRadialWeight s * (Real.log s - Real.log x) := by
      unfold graetzVolterraKernel graetzRadialWeight; ring
    rcases (hsx.2.trans hx.2).lt_or_eq with h1 | h1
    · rw [hs ⟨hsx.1, h1⟩, hw]; ring
    · subst h1
      simp [hg, graetzVolterraKernel, graetzRadialWeight]
  have hUvol' : ∀ x ∈ Ioc (0 : ℝ) 1,
      U x = U 0 + l * ∫ s in (0 : ℝ)..x, graetzVolterraKernel x s * U s := by
    intro x hx
    rw [hUvol x hx, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr_ae (hsubst x hx)]
  -- integrability of the Volterra integrand for `U`
  have hVUI : ∀ x ∈ Ioc (0 : ℝ) 1,
      IntervalIntegrable (fun s => graetzVolterraKernel x s * U s) volume 0 x := by
    intro x hx
    have hsub0 : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1.le, hU01]; exact Icc_subset_Icc le_rfl hx.2
    have hi : IntervalIntegrable (fun s => l⁻¹ * ((Real.log s - Real.log x) * g s)) volume 0 x := by
      have h1 : IntervalIntegrable (fun s => Real.log s * g s - Real.log x * g s) volume 0 x :=
        (hLgI.mono_set hsub0).sub ((hgI.mono_set hsub0).const_mul _)
      refine (h1.const_mul l⁻¹).congr_ae (ae_of_all _ fun s => ?_)
      simp only; ring
    refine hi.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hsubst x hx] with s hs hsx
    rw [hs hsx]; field_simp
  -- (f) the regular mode and the difference `E`
  set R := graetzMode l with hR
  have hRc : Continuous R := graetzMode_continuous l
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hRc.continuousOn
  set E : ℝ → ℝ := fun x => U x - U 0 * R x with hE
  have hEvol : ∀ x ∈ Ioc (0 : ℝ) 1,
      E x = l * ∫ s in (0 : ℝ)..x, graetzVolterraKernel x s * E s := by
    intro x hx
    have hRI : IntervalIntegrable (fun s => graetzVolterraKernel x s * R s) volume 0 x :=
      ((graetzVolterraKernel_continuous x).mul hRc).intervalIntegrable _ _
    have hsplit : (∫ s in (0 : ℝ)..x, graetzVolterraKernel x s * E s) =
        (∫ s in (0 : ℝ)..x, graetzVolterraKernel x s * U s) -
          U 0 * ∫ s in (0 : ℝ)..x, graetzVolterraKernel x s * R s := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hVUI x hx)
        (hRI.const_mul _)]
      congr 1; ext s; simp only [hE]; ring
    simp only [hE]
    rw [hsplit, hUvol' x hx, hR, graetz_mode_volterra l hx.1]
    ring
  set M : ℝ := MU + |U 0| * MR with hM
  have hEb : ∀ x ∈ Ioc (0 : ℝ) 1, |E x| ≤ M := by
    intro x hx
    simp only [hE]
    have h1 := hUb x ⟨hx.1.le, hx.2⟩
    have h2 : ‖R x‖ ≤ MR := hMR x ⟨hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs] at h2
    calc |U x - U 0 * R x| ≤ |U x| + |U 0| * |R x| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ MU + |U 0| * MR := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  -- (g) iteration
  have hiter : ∀ n : ℕ, ∀ x ∈ Ioc (0 : ℝ) 1, |E x| ≤ M * (|l| * x) ^ n / n.factorial := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hEb x hx
    | succ n ih =>
      intro x hx
      rw [hEvol x hx, abs_mul]
      have hb := intervalIntegral.norm_integral_le_of_norm_le hx.1.le
        (f := fun s => graetzVolterraKernel x s * E s)
        (g := fun s => M * |l| ^ n / n.factorial * s ^ n)
        (ae_of_all _ fun s hs => by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hV := graetzVolterraKernel_abs_le hx.1 hx.2 ⟨hs.1.le, hs.2⟩
          have hE' := ih s ⟨hs.1, hs.2.trans hx.2⟩
          have hEn : 0 ≤ |E s| := abs_nonneg _
          calc |graetzVolterraKernel x s| * |E s| ≤ 1 * |E s| :=
                mul_le_mul_of_nonneg_right (hV.trans hx.2) hEn
            _ ≤ M * (|l| * s) ^ n / n.factorial := by rw [one_mul]; exact hE'
            _ = M * |l| ^ n / n.factorial * s ^ n := by rw [mul_pow]; ring)
        ((continuous_const.mul (continuous_pow n)).intervalIntegrable (μ := volume) 0 x)
      rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow] at hb
      calc |l| * |∫ s in (0 : ℝ)..x, graetzVolterraKernel x s * E s|
          ≤ |l| * (M * |l| ^ n / n.factorial * ((x ^ (n + 1) - 0 ^ (n + 1)) / (n + 1))) :=
            mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = M * (|l| * x) ^ (n + 1) / (n + 1).factorial := by
            rw [Nat.factorial_succ]; push_cast
            rw [zero_pow (Nat.succ_ne_zero n), mul_pow]
            field_simp
            ring
  have hE0 : ∀ x ∈ Ioc (0 : ℝ) 1, E x = 0 := by
    intro x hx
    have ht : Tendsto (fun n : ℕ => M * ((|l| * x) ^ n / n.factorial)) atTop (𝓝 (M * 0)) :=
      (FloorSemiring.tendsto_pow_div_factorial_atTop (|l| * x)).const_mul M
    rw [mul_zero] at ht
    have hle : |E x| ≤ 0 :=
      ge_of_tendsto ht (Eventually.of_forall fun n => by
        have := hiter n x hx; rwa [mul_div_assoc] at this)
    exact abs_nonpos_iff.mp hle
  -- (h) conclusion
  refine ⟨l * U 0, ?_, ?_⟩
  · have hcoe : (graetzSymMode l : ℝ → ℝ) =ᵐ[vol01]
        fun r => Real.sqrt (graetzRadialWeight r) * graetzMode l r := MemLp.coeFn_toLp _
    refine Lp.ext ?_
    filter_upwards [hfU, Lp.coeFn_smul (l * U 0) (graetzSymMode l), hcoe,
      ae_restrict_mem measurableSet_Ioo] with x hx hs hc hxI
    rw [hs, Pi.smul_apply, hc, smul_eq_mul, hx]
    have := hE0 x ⟨hxI.1, hxI.2.le⟩
    simp only [hE] at this
    rw [sub_eq_zero.mp this]
    ring
  · have hU1 : U 1 = 0 := by
      simp only [hU]
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y hy => by
        rw [hU01] at hy
        simp [graetzLogKernel, max_eq_left hy.2] ]
      simp
    have := hE0 1 ⟨one_pos, le_rfl⟩
    simp only [hE, hU1, hR, graetzMode_one] at this
    linear_combination (-l) * this

/-- **Completeness of the Graetz modes.** The symmetrized regular modes `√w · R_q`, over all
Graetz eigenvalues `q` (`graetzSeries q 1 = 0`), have trivial orthogonal complement in
`L²(0,1)`. -/
theorem graetz_modes_complete :
    (Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
      graetzSymMode q.1))ᗮ = ⊥ := by
  set S := Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
    graetzSymMode q.1)
  have hle : (⨆ μ, Module.End.eigenspace (graetzOp : Module.End ℝ HL) μ) ≤ S := by
    refine iSup_le fun μ => ?_
    intro f hf
    rw [Module.End.mem_eigenspace_iff] at hf
    by_cases hμ : μ = 0
    · subst hμ
      have : f = 0 := graetzOp_injective (by simpa using hf)
      rw [this]; exact S.zero_mem
    · obtain ⟨c, hfc, hwall⟩ := graetzOp_eigenvector_mode hμ hf
      by_cases hc : c = 0
      · rw [hfc, hc, zero_smul]; exact S.zero_mem
      · have hq : graetzSeries (1 / μ) 1 = 0 := (mul_eq_zero.mp hwall).resolve_left hc
        rw [hfc]
        exact S.smul_mem c (Submodule.subset_span ⟨⟨1 / μ, hq⟩, rfl⟩)
  rw [eq_bot_iff]
  calc Sᗮ ≤ (⨆ μ, Module.End.eigenspace (graetzOp : Module.End ℝ HL) μ)ᗮ :=
        Submodule.orthogonal_le hle
    _ = ⊥ := graetzOp_eigenspaces_dense
    _ ≤ ⊥ := le_rfl

/-- **Completeness, density form**: the span of the symmetrized modes is dense in `L²(0,1)`. -/
theorem graetz_modes_dense :
    (Submodule.span ℝ (Set.range fun q : {q : ℝ // graetzSeries q 1 = 0} =>
      graetzSymMode q.1)).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr graetz_modes_complete

end Coelestis.ChemicalEngineering
