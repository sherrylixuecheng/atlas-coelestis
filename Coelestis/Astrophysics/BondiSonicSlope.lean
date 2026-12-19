import Coelestis.Astrophysics.BondiIsothermalGlobalBranch
import Mathlib

/-!
# AC-16 · The transonic slope of the isothermal Bondi branch

Radius and Mach number are normalized at the critical point. The two
Bernoulli potentials have equal quadratic leading terms there, as
seen by Cauchy's mean value theorem. A logarithmic bound first forces
the selected roots to approach one. The ratio of quadratic remainders
controls the squared slope, and the transonic branch inequalities fix
its negative sign. No regularity of the selected root is assumed.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.Astrophysics

theorem bondi_potential_quadratic (f u : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f ((x-1) * u x) x)
    (hu : ContinuousAt u 1) :
    Tendsto (fun x => (f x - f 1) / (x-1)^2) (𝓝[≠] 1) (𝓝 (u 1 / 2)) := by
  let g (y : ℝ) := (y - 1)^2
  have hSquare (y : ℝ) : HasDerivAt g (2 * (y - 1)) y := by
    apply (((hasDerivAt_id' y).sub_const 1).pow 2).congr_deriv
    norm_num
  have hContF : ContinuousOn f (Ioi 0) := fun y hy =>
    (hf y hy).continuousAt.continuousWithinAt
  have hContG : Continuous g := by unfold g; fun_prop
  have hCauchy {a b : ℝ} (ha : 0 < a) (hab : a < b) :
      ∃ y ∈ Ioo a b, (g b - g a) * ((y - 1) * u y) =
        (f b - f a) * (2 * (y - 1)) :=
    exists_ratio_hasDerivAt_eq_ratio_slope f (fun y => (y - 1) * u y) hab
      (hContF.mono (fun y hy => ha.trans_le hy.1))
      (fun y hy => hf y (ha.trans hy.1)) g (fun y => 2 * (y - 1))
      hContG.continuousOn (fun y _ => hSquare y)
  have hRatio (x : ℝ) (hx : 0 < x) (hne : x ≠ 1) :
      ∃ y ∈ Ioo (min x 1) (max x 1),
        (f x - f 1) / (x - 1)^2 = u y / 2 := by
    rcases lt_or_gt_of_ne hne with hl | hr
    · obtain ⟨y, hy, hCross⟩ := hCauchy hx hl
      refine ⟨y, by simpa only [min_eq_left hl.le, max_eq_right hl.le] using hy, ?_⟩
      apply (div_eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hne)) (by norm_num)).2
      apply mul_right_cancel₀ (sub_ne_zero.mpr hy.2.ne)
      dsimp [g] at hCross
      linear_combination hCross
    · obtain ⟨y, hy, hCross⟩ := hCauchy zero_lt_one hr
      refine ⟨y, by simpa only [min_eq_right hr.le, max_eq_left hr.le] using hy, ?_⟩
      apply (div_eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hne)) (by norm_num)).2
      apply mul_right_cancel₀ (sub_ne_zero.mpr hy.1.ne')
      dsimp [g] at hCross
      linear_combination -hCross
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp (hu.div_const 2) ε hε
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one),
    eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (1 : ℝ) hδ),
    self_mem_nhdsWithin] with x hx hNear (hne : x ≠ 1)
  obtain ⟨y, hy, heq⟩ := hRatio x hx hne
  have hDistance : dist y 1 ≤ dist x 1 := by
    simp only [Real.dist_eq]
    rcases le_total x 1 with hl | hr
    · rw [min_eq_left hl, max_eq_right hl] at hy
      rw [abs_of_nonpos (sub_nonpos.mpr hy.2.le), abs_of_nonpos (sub_nonpos.mpr hl)]
      linarith only [hy.1]
    · rw [min_eq_right hr, max_eq_left hr] at hy
      rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le), abs_of_nonneg (sub_nonneg.mpr hr)]
      linarith only [hy.2]
  rw [heq]
  exact hClose (hDistance.trans_lt hNear)

theorem bondi_sonic_quadratic (f u : ℝ → ℝ)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f ((x-1) * u x) x)
    (hu : ContinuousAt u 1) (h₁ : u 1 = 2) :
    Tendsto (fun x => (f x - f 1) / (x-1)^2) (𝓝[≠] 1) (𝓝 1) := by
  simpa [h₁] using bondi_potential_quadratic f u hf hu

theorem bondi_isothermal_sonic_derivative (M : ℝ → ℝ)
    (hM : ∀ x, 0 < x → IsBondiIsothermalMach x (M x)) :
    HasDerivAt M (-1) 1 := by
  have h₁ : M 1 = 1 := (hM 1 zero_lt_one).2.2.2.2 rfl
  have hw : Tendsto (fun w => (bondiMachPotential w - bondiMachPotential 1) / (w-1)^2)
      (𝓝[≠] 1) (𝓝 1) := by
    refine bondi_sonic_quadratic _ (fun w => (w+1)/w) ?_ (by fun_prop (disch := norm_num)) (by norm_num)
    intro w hw
    apply ((((hasDerivAt_id' w).pow 2).div_const 2).sub
      (Real.hasDerivAt_log hw.ne')).congr_deriv
    norm_num
    field_simp
    ring
  have hr (x : ℝ) (hx : 0 < x) :
      HasDerivAt bondiRadiusPotential ((x-1) * (2 / x^2)) x := by
    apply (((((Real.hasDerivAt_log hx.ne').const_mul 2).add
      ((hasDerivAt_const x (2 : ℝ)).div (hasDerivAt_id' x) hx.ne')).sub_const
        (3/2 : ℝ))).congr_deriv
    field_simp
    ring
  have hR := bondi_sonic_quadratic bondiRadiusPotential (fun x => 2 / x^2)
    hr (by fun_prop (disch := norm_num)) (by norm_num)
  have hp : ∀ᶠ x : ℝ in 𝓝[≠] 1, 0 < x :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
  have hn : ∀ᶠ x : ℝ in 𝓝[≠] 1, x ≠ 1 := self_mem_nhdsWithin
  have hside : ∀ᶠ x : ℝ in 𝓝[≠] 1, M x ≠ 1 ∧ (M x - 1) / (x - 1) < 0 := by
    filter_upwards [hp,hn] with x hx hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · have ht := (hM x hx).2.2.1 hl
      exact ⟨ht.ne', div_neg_of_pos_of_neg (sub_pos.mpr ht) (sub_neg.mpr hl)⟩
    · have ht := (hM x hx).2.2.2.1 hl
      exact ⟨ht.ne, div_neg_of_neg_of_pos (sub_neg.mpr ht) (sub_pos.mpr hl)⟩
  have hMachOne : bondiMachPotential 1 = 1/2 := by norm_num [bondiMachPotential]
  have hRadiusOne : bondiRadiusPotential 1 = 1/2 := by norm_num [bondiRadiusPotential]
  have hRadiusZero : Tendsto (fun x => 2 * (bondiRadiusPotential x - 1/2))
      (𝓝[≠] 1) (𝓝 0) := by
    simpa only [hRadiusOne, sub_self, mul_zero] using
      (tendsto_const_nhds.mul ((hr 1 zero_lt_one).continuousAt.tendsto.sub_const (1/2))).mono_left
        (nhdsWithin_le_nhds (s := {1}ᶜ))
  have hm : Tendsto M (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.2 (fun ε hε => ?_),
      hside.mono (fun _ h => h.1)⟩
    filter_upwards [hp, Metric.tendsto_nhds.1 hRadiusZero (ε^2) (sq_pos_of_pos hε)] with x hx hNear
    have hBound : (M x - 1)^2 ≤ 2 * (bondiRadiusPotential x - 1/2) := by
      rw [← (hM x hx).2.1, bondiMachPotential]
      nlinarith only [Real.log_le_sub_one_of_pos (hM x hx).1]
    have hAbs : |2 * (bondiRadiusPotential x - 1/2)| < ε^2 := by
      simpa only [Real.dist_eq, sub_zero] using hNear
    have hSmall := (le_abs_self _).trans_lt hAbs
    have hSquare : |M x - 1|^2 < ε^2 := by rw [sq_abs]; exact hBound.trans_lt hSmall
    rw [Real.dist_eq]
    exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp hSquare
  have hSlopeSq : Tendsto (fun x => slope M 1 x ^ 2) (𝓝[≠] 1) (𝓝 1) := by
    have hQuot := hR.div (hw.comp hm) one_ne_zero
    rw [div_one] at hQuot
    apply hQuot.congr'
    filter_upwards [hside, hp, hn] with x hs hx hne
    have hRadiusNonzero : bondiRadiusPotential x - 1/2 ≠ 0 :=
      (sub_pos.mpr (bondi_radiusPotential_gt hx hne)).ne'
    change ((bondiRadiusPotential x - bondiRadiusPotential 1) / (x - 1)^2) /
      ((bondiMachPotential (M x) - bondiMachPotential 1) / (M x - 1)^2) = slope M 1 x ^ 2
    rw [(hM x hx).2.1, hMachOne, hRadiusOne, slope_def_field, h₁]
    have hScaledNonzero : bondiRadiusPotential x * 2 - 1 ≠ 0 := by
      intro hZero
      apply hRadiusNonzero
      linarith only [hZero]
    field_simp [sub_ne_zero.mpr hs.1, sub_ne_zero.mpr hne, hScaledNonzero]
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hSlopeSq ε hε, hside] with x hSmall hSign
  let d := slope M 1 x
  have hd : d < 0 := by simpa [d, slope_def_field, h₁] using hSign.2
  have hFactor : |d + 1| ≤ |d^2 - 1| := calc
    |d + 1| ≤ (1 - d) * |d + 1| :=
      le_mul_of_one_le_left (abs_nonneg _) (by linarith only [hd])
    _ = |d^2 - 1| := by
      rw [show d^2 - 1 = (d - 1) * (d + 1) by ring, abs_mul,
        abs_of_nonpos (sub_nonpos.mpr (hd.le.trans zero_le_one))]
      congr 1
      ring
  change dist d (-1) < ε
  rw [Real.dist_eq, sub_neg_eq_add]
  exact hFactor.trans_lt (by simpa only [Real.dist_eq] using hSmall)

end Coelestis.Astrophysics
