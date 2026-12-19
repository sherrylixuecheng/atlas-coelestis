import Coelestis.Astrophysics.BondiSonicSlope
import Coelestis.Astrophysics.BondiPolytropicGlobalBranch

/-!
# AC-16 · Polytropic sonic crossing

Work with positive normalized radius and Mach number, 1 < γ < 5/3.
Both critical Bernoulli potentials have equal value and zero derivative
at one. Their curvatures need not agree. Monotonicity traps the selected
root near one, and the ratio of quadratic increments determines the
transonic derivative. This concerns the first derivative at the sonic
point, not higher regularity or time-dependent stability.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.Astrophysics

theorem bondi_selected_sonic_slope (F H u v M : ℝ → ℝ)
    (hF : ∀ y : ℝ, 0 < y → HasDerivAt F ((y-1)*u y) y)
    (hH : ∀ y : ℝ, 0 < y → HasDerivAt H ((y-1)*v y) y)
    (hu : ContinuousAt u 1) (hv : ContinuousAt v 1)
    (hpos : ∀ y, 0 < y → 0 < u y)
    (hM : ∀ x : ℝ, 0 < x → 0 < M x ∧ F (M x) = H x ∧
      (x < 1 → 1 < M x) ∧ (1 < x → M x < 1) ∧ (x = 1 → M x = 1)) :
    HasDerivAt M (-Real.sqrt (v 1 / u 1)) 1 := by
  have hone := (hM 1 zero_lt_one).2.2.2.2 rfl
  have he : F 1 = H 1 := by simpa [hone] using (hM 1 zero_lt_one).2.1
  have hlo : StrictAntiOn F (Ioc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
      (fun y hy => (hF y hy.1).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Ioc] at hy
    rw [(hF y hy.1).deriv]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hy.2) (hpos y hy.1)
  have hhi : StrictMonoOn F (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun y hy => (hF y (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt)
    intro y hy
    rw [interior_Ici] at hy
    rw [(hF y (zero_lt_one.trans hy)).deriv]
    exact mul_pos (sub_pos.mpr hy) (hpos y (zero_lt_one.trans hy))
  have hOne : (1 : ℝ) ∈ Ici 1 := mem_Ici.mpr le_rfl
  have hp : ∀ᶠ x : ℝ in 𝓝[≠] 1, 0 < x :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
  have hn : ∀ᶠ x : ℝ in 𝓝[≠] 1, x ≠ 1 := self_mem_nhdsWithin
  have hlim : Tendsto H (𝓝[≠] 1) (𝓝 (F 1)) := by
    rw [he]
    exact (hH 1 zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hm : Tendsto M (𝓝[≠] 1) (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro z hz
      by_cases hz' : 0 < z
      · have hzF := hlo ⟨hz',hz.le⟩ ⟨zero_lt_one,le_rfl⟩ hz
        filter_upwards [hp,hlim.eventually (gt_mem_nhds hzF)] with x hx h
        by_contra! hle
        rw [← (hM x hx).2.1] at h
        exact h.not_ge (hlo.antitoneOn ⟨(hM x hx).1,hle.trans hz.le⟩ ⟨hz',hz.le⟩ hle)
      · exact hp.mono fun x hx => (le_of_not_gt hz').trans_lt (hM x hx).1
    · intro z hz
      have hzF := hhi hOne (mem_Ici.mpr hz.le) hz
      filter_upwards [hp,hlim.eventually (gt_mem_nhds hzF)] with x hx h
      by_contra! hle
      rw [← (hM x hx).2.1] at h
      exact h.not_ge (hhi.monotoneOn (mem_Ici.mpr hz.le) (mem_Ici.mpr (hz.le.trans hle)) hle)
  have hs : ∀ᶠ x : ℝ in 𝓝[≠] 1,
      M x ≠ 1 ∧ (M x-1)/(x-1) < 0 ∧ F 1 < H x := by
    filter_upwards [hp,hn] with x hx hne
    rw [← (hM x hx).2.1]
    rcases lt_or_gt_of_ne hne with hl|hl
    · have ht := (hM x hx).2.2.1 hl
      exact ⟨ht.ne',div_neg_of_pos_of_neg (sub_pos.mpr ht) (sub_neg.mpr hl),
        hhi hOne (mem_Ici.mpr ht.le) ht⟩
    · have ht := (hM x hx).2.2.2.1 hl
      exact ⟨ht.ne,div_neg_of_neg_of_pos (sub_neg.mpr ht) (sub_pos.mpr hl),
        hlo ⟨(hM x hx).1,ht.le⟩ ⟨zero_lt_one,le_rfl⟩ ht⟩
  have hpun : Tendsto M (𝓝[≠] 1) (𝓝[≠] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨hm, hs.mono fun _ h => h.1⟩
  have ht := ((bondi_potential_quadratic H v hH hv).div
    ((bondi_potential_quadratic F u hF hu).comp hpun)
    (div_ne_zero (hpos 1 zero_lt_one).ne' (by norm_num))).sqrt.neg
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)] at ht
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine ht.congr' ?_
  filter_upwards [hs,hp,hn] with x h hx hne
  change -Real.sqrt (((H x - H 1) / (x-1)^2) /
    ((F (M x) - F 1) / (M x-1)^2)) = slope M 1 x
  rw [(hM x hx).2.1, ← he, slope_def_field, hone]
  rw [show (H x - F 1) / (x-1)^2 / ((H x - F 1) / (M x-1)^2) =
      ((M x-1)/(x-1))^2 by
        field_simp [sub_ne_zero.mpr h.1, sub_ne_zero.mpr hne, (sub_pos.mpr h.2.2).ne'],
    Real.sqrt_sq_eq_abs, abs_of_neg h.2.1, neg_neg]

/-- The squared magnitude is (5−3γ)/2 in sonic units. -/
theorem bondi_polytropic_sonic_derivative (γ : ℝ) (hγ₁ : 1 < γ) (hγ₂ : γ < 5 / 3)
    (M : ℝ → ℝ) (hM : ∀ x : ℝ, 0 < x → IsBondiPolytropicMach γ x (M x)) :
    HasDerivAt M (-Real.sqrt ((5 - 3*γ)/2)) 1 := by
  let b := bondiPolytropicExponent γ
  have hγp : 0 < γ + 1 := by linarith
  have hb : 0 < b := div_pos (by linarith) hγp
  have hb' : b < 1 / 2 := (div_lt_iff₀ hγp).mpr (by linarith)
  let P := fun a c y : ℝ => c / (a+c) * y ^ a + a / (a+c) * y ^ (-c)
  have hd (a c y : ℝ) (hy : 0 < y) : HasDerivAt (P a c)
      (a*c/(a+c) * y^(-c-1) * (y^(a+c)-1)) y := by
    apply (((Real.hasDerivAt_rpow_const (p := a) (Or.inl hy.ne')).const_mul (c/(a+c))).add
      ((Real.hasDerivAt_rpow_const (p := -c) (Or.inl hy.ne')).const_mul (a/(a+c)))).congr_deriv
    rw [mul_sub, mul_one, mul_assoc _ _ (y ^ (a+c)), ← Real.rpow_add hy,
      show -c - 1 + (a+c) = a-1 by ring]
    ring
  let u := fun y : ℝ => (2-b)*b/2 * y^(-b-1) * (y+1)
  let v := fun y : ℝ => (2*b)*(1-2*b) * y^(-(1-2*b)-1)
  have hf (y : ℝ) (hy : 0 < y) : HasDerivAt (P (2-b) b) ((y-1)*u y) y := by
    apply (hd (2-b) b y hy).congr_deriv
    rw [sub_add_cancel, Real.rpow_two]
    unfold u
    ring
  have hh (y : ℝ) (hy : 0 < y) : HasDerivAt (P (2*b) (1-2*b)) ((y-1)*v y) y := by
    apply (hd (2*b) (1-2*b) y hy).congr_deriv
    rw [show 2*b + (1-2*b) = 1 by ring, Real.rpow_one]
    unfold v
    ring
  have hu : ContinuousAt u 1 := by unfold u; fun_prop (disch := norm_num)
  have hv : ContinuousAt v 1 := by unfold v; fun_prop (disch := norm_num)
  have hup (y : ℝ) (hy : 0 < y) : 0 < u y := by
    have ht : 0 < 2-b := by linarith
    unfold u
    positivity
  have hval : v 1 / u 1 = (5-3*γ)/2 := by
    simp only [u,v,Real.one_rpow,mul_one]
    have ht : 0 < 2-b := by linarith
    rw [div_eq_iff (by positivity)]
    unfold b bondiPolytropicExponent
    field_simp <;> ring
  rw [← hval]
  exact bondi_selected_sonic_slope (P (2-b) b) (P (2*b) (1-2*b)) u v M hf hh hu hv hup hM

end Coelestis.Astrophysics
