import Mathlib

/-!
# EA-13 · Continuum single pile-up: the finite Hilbert transform of `√((d − s)/s)`

Setting: a single pile-up of like edge (or screw) dislocations on the slip segment `(0, d)` against
an obstacle at `s = d`, in the continuum (density) description. With interaction constant `A`
(`A = μb/(2π(1−ν))` for edges, `μb/(2π)` for screws) and resolved shear stress `τ`, equilibrium of
the density `n` is the Cauchy singular equation `A · PV ∫₀ᵈ n(s)/(x − s) ds = τ` for `0 < x < d`.

Version: the classical solution `n(s) = (τ/(πA)) √((d − s)/s)` (Eshelby–Frank–Nabarro 1951; recalled
by Zhang–Nelson, arXiv:2009.14402, eqs. (B11)–(B12), for a segment centred at the origin). Proved
here, with the principal value as the limit of integrals over `(0, d)` with `[x − ε, x + ε]` removed:

* `PV ∫₀ᵈ √((d − s)/s)/(x − s) ds = π` for every `0 < x < d`;
* `∫₀ᵈ √((d − s)/s) ds = πd/2`, so the pile-up holds `N = τd/(2A)` dislocations;
* hence `n` solves the equilibrium equation and `N = π(1 − ν)τd/(μb)` for edge dislocations.

Proof sketch: substitute `s = d sin²α`, `α ∈ (0, π/2)`. The density becomes `cot α`, and after
subtracting the value at `x = d sin²β` the integrand becomes `2 cot β cot(α + β) + 2`, which has the
elementary antiderivative `2 cot β log sin(α + β) + 2α`. The subtracted part contributes
`√((d − x)/x) · log(x/(d − x))` exactly for every small `ε`.

Not covered: uniqueness of the bounded-at-`d` solution, the discrete Eshelby–Frank–Nabarro
equilibrium (zeros of Laguerre polynomials) and its continuum limit, and the tip-stress concentration.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open MeasureTheory Filter Set Topology

/-- Normalized continuum pile-up density `√((d − s)/s)` on `(0, d)`. -/
noncomputable def pileUpDensity (d s : ℝ) : ℝ := √((d - s) / s)

/-- The pile-up integrand with its value at `x` subtracted, `(ρ(s) − ρ(x))/(x − s)`. -/
noncomputable def pileUpRegularized (d x s : ℝ) : ℝ :=
  (pileUpDensity d s - pileUpDensity d x) / (x - s)

private theorem measurable_density (d : ℝ) : Measurable (pileUpDensity d) := by
  unfold pileUpDensity; fun_prop

private theorem measurable_regularized (d x : ℝ) : Measurable (pileUpRegularized d x) := by
  unfold pileUpRegularized
  exact ((measurable_density d).sub measurable_const).div (measurable_const.sub measurable_id)

/-! ### The substitution `s = d sin² α` -/

private theorem sub_image (d : ℝ) (hd : 0 < d) :
    (fun α : ℝ => d * Real.sin α ^ 2) '' Ioo 0 (Real.pi / 2) = Ioo 0 d := by
  ext s
  constructor
  · rintro ⟨α, ⟨h0, h1⟩, rfl⟩
    have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
    have hs1 : Real.sin α < 1 := by
      rw [← Real.sin_pi_div_two]
      exact Real.strictMonoOn_sin ⟨by linarith, by linarith⟩
        ⟨by linarith [Real.pi_pos], le_rfl⟩ h1
    refine ⟨by positivity, ?_⟩
    show d * Real.sin α ^ 2 < d
    have h2 : Real.sin α ^ 2 < 1 := by nlinarith
    calc d * Real.sin α ^ 2 < d * 1 := mul_lt_mul_of_pos_left h2 hd
      _ = d := mul_one d
  · rintro ⟨h0, h1⟩
    have hq0 : 0 < s / d := div_pos h0 hd
    have hq1 : s / d < 1 := (div_lt_one hd).mpr h1
    have hr0 : 0 < √(s / d) := Real.sqrt_pos.mpr hq0
    have hr1 : √(s / d) < 1 := by
      rw [Real.sqrt_lt' one_pos]; simpa using hq1
    refine ⟨Real.arcsin √(s / d), ⟨Real.arcsin_pos.mpr hr0, Real.arcsin_lt_pi_div_two.mpr hr1⟩, ?_⟩
    simp only
    rw [Real.sin_arcsin (by linarith) hr1.le, Real.sq_sqrt hq0.le]
    field_simp

private theorem sub_injOn (d : ℝ) (hd : 0 < d) :
    InjOn (fun α : ℝ => d * Real.sin α ^ 2) (Ioo 0 (Real.pi / 2)) := by
  intro a ha b hb hab
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2, Real.pi_pos])
  have hsb : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2, Real.pi_pos])
  have h2 : Real.sin a ^ 2 = Real.sin b ^ 2 := by
    have := mul_left_cancel₀ hd.ne' hab
    simpa using this
  have h3 : Real.sin a = Real.sin b := by
    nlinarith [sq_nonneg (Real.sin a - Real.sin b), sq_nonneg (Real.sin a + Real.sin b)]
  exact Real.injOn_sin ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.2]⟩
    ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2]⟩ h3

private theorem sub_deriv (d : ℝ) (α : ℝ) :
    HasDerivAt (fun α : ℝ => d * Real.sin α ^ 2) (2 * d * Real.sin α * Real.cos α) α := by
  have h := ((Real.hasDerivAt_sin α).pow 2).const_mul d
  exact h.congr_deriv (by simp only [Nat.cast_ofNat]; ring)

private theorem sub_integral (d : ℝ) (hd : 0 < d) (g : ℝ → ℝ) :
    (∫ s in Ioo 0 d, g s) = ∫ α in Ioo 0 (Real.pi / 2),
      |2 * d * Real.sin α * Real.cos α| • g (d * Real.sin α ^ 2) := by
  rw [← sub_image d hd]
  exact integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun α _ => (sub_deriv d α).hasDerivWithinAt) (sub_injOn d hd) g

private theorem sub_integrableOn (d : ℝ) (hd : 0 < d) (g : ℝ → ℝ) :
    IntegrableOn g (Ioo 0 d) ↔ IntegrableOn (fun α =>
      |2 * d * Real.sin α * Real.cos α| • g (d * Real.sin α ^ 2)) (Ioo 0 (Real.pi / 2)) := by
  rw [← sub_image d hd]
  exact integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun α _ => (sub_deriv d α).hasDerivWithinAt) (sub_injOn d hd) g

private theorem trig_pos {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    0 < Real.sin α ∧ 0 < Real.cos α :=
  ⟨Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩⟩

private theorem density_sub (d : ℝ) (hd : 0 < d) {α : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2)) :
    pileUpDensity d (d * Real.sin α ^ 2) = Real.cos α / Real.sin α := by
  obtain ⟨hs, hc⟩ := trig_pos hα
  unfold pileUpDensity
  have h : (d - d * Real.sin α ^ 2) / (d * Real.sin α ^ 2) = (Real.cos α / Real.sin α) ^ 2 := by
    rw [div_pow, Real.cos_sq']
    field_simp
  rw [h, Real.sqrt_sq (div_nonneg hc.le hs.le)]

/-! ### Total number of dislocations -/

/-- `∫₀ᵈ √((d − s)/s) ds = πd/2`. -/
theorem pileUpDensity_integral (d : ℝ) (hd : 0 < d) :
    (∫ s in Ioo 0 d, pileUpDensity d s) = Real.pi * d / 2 := by
  rw [sub_integral d hd]
  have hcongr : EqOn (fun α => |2 * d * Real.sin α * Real.cos α| • pileUpDensity d (d * Real.sin α ^ 2))
      (fun α => 2 * d * Real.cos α ^ 2) (Ioo 0 (Real.pi / 2)) := by
    intro α hα
    obtain ⟨hs, hc⟩ := trig_pos hα
    simp only [smul_eq_mul]
    rw [density_sub d hd hα, abs_of_pos (by positivity)]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), intervalIntegral.integral_const_mul,
    integral_cos_sq]
  simp
  ring

/-! ### The regularized integral -/

private theorem regularized_sub (d : ℝ) (hd : 0 < d) {α β : ℝ} (hα : α ∈ Ioo 0 (Real.pi / 2))
    (hβ : β ∈ Ioo 0 (Real.pi / 2)) (hne : α ≠ β) :
    |2 * d * Real.sin α * Real.cos α| • pileUpRegularized d (d * Real.sin β ^ 2) (d * Real.sin α ^ 2) =
      2 * (Real.cos β / Real.sin β) * (Real.cos (α + β) / Real.sin (α + β)) + 2 := by
  obtain ⟨hsa, hca⟩ := trig_pos hα
  obtain ⟨hsb, hcb⟩ := trig_pos hβ
  have hsum : 0 < Real.sin (α + β) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, hβ.1]) (by linarith [hα.2, hβ.2])
  have hsq : Real.sin β ^ 2 - Real.sin α ^ 2 ≠ 0 := by
    intro h
    apply hne
    have h2 : Real.sin α ^ 2 = Real.sin β ^ 2 := by linarith
    have h3 : Real.sin α = Real.sin β := by
      nlinarith [sq_nonneg (Real.sin α - Real.sin β), sq_nonneg (Real.sin α + Real.sin β)]
    exact Real.injOn_sin ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2]⟩
      ⟨by linarith [hβ.1, Real.pi_pos], by linarith [hβ.2]⟩ h3
  simp only [smul_eq_mul, pileUpRegularized]
  rw [density_sub d hd hα, density_sub d hd hβ, abs_of_pos (by positivity), Real.cos_add, Real.sin_add]
  rw [Real.sin_add] at hsum
  set Sa := Real.sin α
  set Ca := Real.cos α
  set Sb := Real.sin β
  set Cb := Real.cos β
  have hA : Sa ^ 2 + Ca ^ 2 = 1 := Real.sin_sq_add_cos_sq α
  have hB : Sb ^ 2 + Cb ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  have hden : d * Sb ^ 2 - d * Sa ^ 2 ≠ 0 := by
    rw [← mul_sub]; exact mul_ne_zero hd.ne' hsq
  have key : 2 * d * Sa * Ca * ((Ca / Sa - Cb / Sb) / (d * Sb ^ 2 - d * Sa ^ 2)) -
      (2 * (Cb / Sb) * ((Ca * Cb - Sa * Sb) / (Sa * Cb + Ca * Sb)) + 2) =
      2 * Ca * Sb * (Ca ^ 2 - Cb ^ 2 + Sa ^ 2 - Sb ^ 2) / ((Sb ^ 2 - Sa ^ 2) * (Ca * Sb + Cb * Sa)) := by
    have hs2 : Ca * Sb + Cb * Sa ≠ 0 := by linarith
    field_simp
    ring
  have hzero : Ca ^ 2 - Cb ^ 2 + Sa ^ 2 - Sb ^ 2 = 0 := by linarith
  rw [hzero, mul_zero, zero_div] at key
  linarith

private theorem regularized_antideriv (β : ℝ) (hβ : β ∈ Ioo 0 (Real.pi / 2)) :
    (∫ α in (0 : ℝ)..(Real.pi / 2),
      2 * (Real.cos β / Real.sin β) * (Real.cos (α + β) / Real.sin (α + β)) + 2) =
      2 * (Real.cos β / Real.sin β) * (Real.log (Real.cos β) - Real.log (Real.sin β)) + Real.pi := by
  have hpos : ∀ α ∈ uIcc 0 (Real.pi / 2), 0 < Real.sin (α + β) := by
    intro α hα
    rw [uIcc_of_le (by linarith [Real.pi_pos])] at hα
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, hβ.1]) (by linarith [hα.2, hβ.2])
  have hd : ∀ α ∈ uIcc 0 (Real.pi / 2), HasDerivAt
      (fun α => 2 * (Real.cos β / Real.sin β) * Real.log (Real.sin (α + β)) + 2 * α)
      (2 * (Real.cos β / Real.sin β) * (Real.cos (α + β) / Real.sin (α + β)) + 2) α := by
    intro α hα
    have hs : HasDerivAt (fun y : ℝ => Real.sin (y + β)) (Real.cos (α + β) * 1) α :=
      ((hasDerivAt_id' α).add_const β).sin
    have hl : HasDerivAt (fun y : ℝ => Real.log (Real.sin (y + β)))
        (Real.cos (α + β) * 1 / Real.sin (α + β)) α := hs.log (hpos α hα).ne'
    have h := (hl.const_mul (2 * (Real.cos β / Real.sin β))).add ((hasDerivAt_id' α).const_mul 2)
    exact h.congr_deriv (by ring)
  have hcont : ContinuousOn (fun α => 2 * (Real.cos β / Real.sin β) *
      (Real.cos (α + β) / Real.sin (α + β)) + 2) (uIcc 0 (Real.pi / 2)) := by
    apply ContinuousOn.add _ continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    exact (by fun_prop : Continuous fun α : ℝ => Real.cos (α + β)).continuousOn.div
      (by fun_prop : Continuous fun α : ℝ => Real.sin (α + β)).continuousOn
      (fun α hα => (hpos α hα).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable)]
  have h1 : Real.sin (Real.pi / 2 + β) = Real.cos β := by rw [add_comm, Real.sin_add_pi_div_two]
  simp only [zero_add, h1, mul_zero, add_zero]
  ring

private theorem ae_ne (β : ℝ) : ∀ᵐ α ∂(volume : Measure ℝ), α ≠ β := by
  simp [ae_iff, measure_singleton]

/-- The regularized pile-up integrand is integrable on `(0, d)` with integral
`π − ρ(x) log(x/(d − x))`. -/
theorem pileUpRegularized_integral (d x : ℝ) (hd : 0 < d) (hx : x ∈ Ioo 0 d) :
    IntegrableOn (pileUpRegularized d x) (Ioo 0 d) ∧
      (∫ s in Ioo 0 d, pileUpRegularized d x s) =
        Real.pi - pileUpDensity d x * Real.log (x / (d - x)) := by
  obtain ⟨β, hβ, rfl⟩ : x ∈ (fun α : ℝ => d * Real.sin α ^ 2) '' Ioo 0 (Real.pi / 2) := by
    rwa [sub_image d hd]
  obtain ⟨hsb, hcb⟩ := trig_pos hβ
  let h : ℝ → ℝ := fun α => 2 * (Real.cos β / Real.sin β) * (Real.cos (α + β) / Real.sin (α + β)) + 2
  have hae : (fun α => |2 * d * Real.sin α * Real.cos α| •
      pileUpRegularized d (d * Real.sin β ^ 2) (d * Real.sin α ^ 2)) =ᵐ[volume.restrict
        (Ioo 0 (Real.pi / 2))] h := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ae_ne β] with α hne hα
    exact regularized_sub d hd hα hβ hne
  have hpos : ∀ α ∈ Icc 0 (Real.pi / 2), 0 < Real.sin (α + β) := fun α hα =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1, hβ.1]) (by linarith [hα.2, hβ.2])
  have hcont : ContinuousOn h (Icc 0 (Real.pi / 2)) := by
    apply ContinuousOn.add _ continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    exact (by fun_prop : Continuous fun α : ℝ => Real.cos (α + β)).continuousOn.div
      (by fun_prop : Continuous fun α : ℝ => Real.sin (α + β)).continuousOn
      (fun α hα => (hpos α hα).ne')
  have hhint : IntegrableOn h (Ioo 0 (Real.pi / 2)) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨(sub_integrableOn d hd _).mpr (hhint.congr_fun_ae hae.symm), ?_⟩
  rw [sub_integral d hd, integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), regularized_antideriv β hβ,
    density_sub d hd hβ]
  have hratio : d * Real.sin β ^ 2 / (d - d * Real.sin β ^ 2) = (Real.sin β / Real.cos β) ^ 2 := by
    have hc2 : Real.cos β ^ 2 = 1 - Real.sin β ^ 2 := Real.cos_sq' β
    have h1 : d - d * Real.sin β ^ 2 = d * Real.cos β ^ 2 := by rw [hc2]; ring
    rw [div_pow, h1]
    field_simp
  rw [hratio, Real.log_pow, Real.log_div hsb.ne' hcb.ne']
  push_cast
  ring

/-! ### The principal value -/

private theorem log_kernel_left (x ε : ℝ) (hε : 0 < ε) (hxε : ε < x) :
    IntegrableOn (fun s => 1 / (x - s)) (Ioo 0 (x - ε)) ∧
      (∫ s in Ioo 0 (x - ε), 1 / (x - s)) = Real.log x - Real.log ε := by
  have hcont : ContinuousOn (fun s : ℝ => 1 / (x - s)) (uIcc 0 (x - ε)) := by
    rw [uIcc_of_le (by linarith)]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => (by linarith [hs.2] : (0 : ℝ) < x - s).ne')
  refine ⟨(hcont.integrableOn_uIcc).mono_set (by rw [uIcc_of_le (by linarith)]; exact Ioo_subset_Icc_self), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ s ∈ uIcc 0 (x - ε), HasDerivAt (fun s => -Real.log (x - s)) (1 / (x - s)) s := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have hne : x - s ≠ 0 := (by linarith [hs.2] : (0 : ℝ) < x - s).ne'
    have hlin : HasDerivAt (fun y : ℝ => x - y) (-1) s := (hasDerivAt_id' s).const_sub x
    have h := (hlin.log hne).neg
    exact h.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp only [sub_sub_cancel, sub_zero]
  ring

private theorem log_kernel_right (d x ε : ℝ) (hε : 0 < ε) (hxε : x + ε < d) :
    IntegrableOn (fun s => 1 / (x - s)) (Ioo (x + ε) d) ∧
      (∫ s in Ioo (x + ε) d, 1 / (x - s)) = Real.log ε - Real.log (d - x) := by
  have hcont : ContinuousOn (fun s : ℝ => 1 / (x - s)) (uIcc (x + ε) d) := by
    rw [uIcc_of_le (by linarith)]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun s hs => (by linarith [hs.1] : x - s < 0).ne)
  refine ⟨(hcont.integrableOn_uIcc).mono_set (by rw [uIcc_of_le (by linarith)]; exact Ioo_subset_Icc_self), ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hd : ∀ s ∈ uIcc (x + ε) d, HasDerivAt (fun s => -Real.log (s - x)) (1 / (x - s)) s := by
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    have hne : s - x ≠ 0 := (by linarith [hs.1] : (0 : ℝ) < s - x).ne'
    have hne' : x - s ≠ 0 := (by linarith [hs.1] : x - s < 0).ne
    have hlin : HasDerivAt (fun y : ℝ => y - x) 1 s := (hasDerivAt_id' s).sub_const x
    have h := (hlin.log hne).neg
    exact h.congr_deriv (by rw [show s - x = -(x - s) by ring, div_neg, neg_neg])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp only [add_sub_cancel_left]
  ring

/-- **Finite Hilbert transform of the pile-up density.** For `0 < x < d`,
`PV ∫₀ᵈ √((d − s)/s)/(x − s) ds = π`, the principal value being the limit of the integrals over
`(0, d)` with `[x − ε, x + ε]` removed. -/
theorem pileUpDensity_hilbert_pv (d x : ℝ) (hd : 0 < d) (hx : x ∈ Ioo 0 d) :
    Tendsto (fun ε => ∫ s in Ioo 0 d \ Icc (x - ε) (x + ε), pileUpDensity d s / (x - s))
      (𝓝[>] 0) (𝓝 Real.pi) := by
  obtain ⟨hreg, hregval⟩ := pileUpRegularized_integral d x hd hx
  set ρx := pileUpDensity d x
  set L := Real.log (x / (d - x))
  -- the excised regularized integrals converge
  have hlim : Tendsto (fun ε => ∫ s in Ioo 0 d \ Icc (x - ε) (x + ε), pileUpRegularized d x s)
      (𝓝[>] 0) (𝓝 (Real.pi - ρx * L)) := by
    rw [← hregval]
    have hrw (ε : ℝ) : (∫ s in Ioo 0 d \ Icc (x - ε) (x + ε), pileUpRegularized d x s) =
        ∫ s in Ioo 0 d, (Icc (x - ε) (x + ε))ᶜ.indicator (pileUpRegularized d x) s := by
      rw [integral_indicator measurableSet_Icc.compl, Measure.restrict_restrict measurableSet_Icc.compl,
        Set.sdiff_eq, Set.inter_comm]
    simp_rw [hrw]
    apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖pileUpRegularized d x s‖)
    · exact Eventually.of_forall fun ε =>
        ((measurable_regularized d x).indicator measurableSet_Icc.compl).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => Eventually.of_forall fun s => by
        rw [Set.indicator_apply]
        split_ifs
        · exact le_rfl
        · simp
    · exact hreg.norm
    · filter_upwards [ae_restrict_of_ae (ae_ne x)] with s hs
      apply tendsto_const_nhds.congr'
      have hpos : 0 < |s - x| := abs_pos.mpr (sub_ne_zero.mpr hs)
      filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
      rw [Set.indicator_of_mem]
      simp only [mem_compl_iff, mem_Icc, not_and_or, not_le]
      rcases lt_or_gt_of_ne hs with h | h
      · left; rw [abs_of_neg (by linarith)] at hε; linarith [hε.2]
      · right; rw [abs_of_pos (by linarith)] at hε; linarith [hε.2]
  have hlim' := hlim.add_const (ρx * L)
  rw [sub_add_cancel] at hlim'
  apply hlim'.congr'
  have hmin : 0 < min x (d - x) := lt_min hx.1 (by linarith [hx.2])
  filter_upwards [Ioo_mem_nhdsGT hmin] with ε hε
  have hεx : ε < x := hε.2.trans_le (min_le_left _ _)
  have hεd : x + ε < d := by linarith [hε.2.trans_le (min_le_right _ _)]
  have hε0 : 0 < ε := hε.1
  have hset : Ioo 0 d \ Icc (x - ε) (x + ε) = Ioo 0 (x - ε) ∪ Ioo (x + ε) d := by
    ext s
    simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_Icc, Set.mem_union, not_and_or, not_le]
    constructor
    · rintro ⟨⟨h0, h1⟩, h | h⟩
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨⟨h0, by linarith⟩, Or.inl h1⟩
      · exact ⟨⟨by linarith, h1⟩, Or.inr h0⟩
  obtain ⟨hl1, hl2⟩ := log_kernel_left x ε hε0 hεx
  obtain ⟨hr1, hr2⟩ := log_kernel_right d x ε hε0 hεd
  have hker : IntegrableOn (fun s => 1 / (x - s)) (Ioo 0 d \ Icc (x - ε) (x + ε)) := by
    rw [hset]; exact hl1.union hr1
  have hkerval : (∫ s in Ioo 0 d \ Icc (x - ε) (x + ε), 1 / (x - s)) = L := by
    rw [hset, setIntegral_union (by
      rw [Set.disjoint_iff]; rintro s ⟨h1, h2⟩; linarith [h1.2, h2.1]) measurableSet_Ioo hl1 hr1,
      hl2, hr2]
    simp only [L]
    rw [Real.log_div hx.1.ne' (by linarith [hx.2])]
    ring
  have hsplit : (fun s => pileUpDensity d s / (x - s)) =
      fun s => pileUpRegularized d x s + ρx * (1 / (x - s)) := by
    funext s
    simp only [pileUpRegularized, ρx]
    rw [mul_one_div, ← add_div, sub_add_cancel]
  rw [hsplit, integral_add (hreg.mono_set sdiff_subset) (hker.const_mul ρx), integral_const_mul,
    hkerval]

/-- **Pile-up equilibrium and count.** The density `n(s) = (τ/(πA)) √((d − s)/s)` solves
`A · PV ∫₀ᵈ n(s)/(x − s) ds = τ` on `(0, d)` and contains `N = τd/(2A)` dislocations. -/
theorem pileUp_equilibrium_and_count (A τ d : ℝ) (hA : A ≠ 0) (hd : 0 < d) :
    (∀ x ∈ Ioo 0 d, Tendsto (fun ε => A * ∫ s in Ioo 0 d \ Icc (x - ε) (x + ε),
        τ / (Real.pi * A) * pileUpDensity d s / (x - s)) (𝓝[>] 0) (𝓝 τ)) ∧
      (∫ s in Ioo 0 d, τ / (Real.pi * A) * pileUpDensity d s) = τ * d / (2 * A) := by
  constructor
  · intro x hx
    have h := ((pileUpDensity_hilbert_pv d x hd hx).const_mul (τ / (Real.pi * A))).const_mul A
    have hval : A * (τ / (Real.pi * A) * Real.pi) = τ := by
      field_simp [Real.pi_ne_zero]
    rw [hval] at h
    refine h.congr fun ε => ?_
    rw [← integral_const_mul]
    congr 2
    funext s
    ring
  · rw [integral_const_mul, pileUpDensity_integral d hd]
    field_simp [Real.pi_ne_zero]

/-- For edge dislocations, `A = μb/(2π(1 − ν))`, the pile-up holds `π(1 − ν)τd/(μb)` dislocations. -/
theorem pileUp_edge_count (μ b ν τ d : ℝ) (hμ : 0 < μ) (hb : 0 < b) (hν : ν < 1) (hd : 0 < d) :
    (∫ s in Ioo 0 d, τ / (Real.pi * (μ * b / (2 * Real.pi * (1 - ν)))) * pileUpDensity d s) =
      Real.pi * (1 - ν) * τ * d / (μ * b) := by
  have hA : μ * b / (2 * Real.pi * (1 - ν)) ≠ 0 := by
    have : 0 < 1 - ν := by linarith
    positivity
  rw [(pileUp_equilibrium_and_count _ τ d hA hd).2]
  have : (1 - ν) ≠ 0 := by linarith
  field_simp [Real.pi_ne_zero]

end Coelestis.Elasticity
