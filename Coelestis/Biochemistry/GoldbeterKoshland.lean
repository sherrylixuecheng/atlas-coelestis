import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BC-10 · Goldbeter–Koshland zero-order ultrasensitivity

Two opposing Michaelis–Menten fluxes interconvert the unmodified and modified forms of a
conserved substrate. With negligible enzyme sequestration, the modified fraction is `x`,
the capacity ratio is `r = V₁/V₂ > 0`, and `j₁, j₂ > 0` are the Michaelis constants divided
by total substrate. The quasi-steady-state balance equates the two normalized fluxes.

Continuity gives an interior balance and monotonicity makes it unique. Completing the square
gives the rationalized Goldbeter–Koshland function, including equal capacities. Bounds from
the balance give the pointwise zero-order step away from equal capacities. The inverse
response yields the 90%/10% input ratio and its limit. At equal capacities the response is
`j₂/(j₁+j₂)`, so the value at the threshold can depend on the approach to zero.

Source: Goldbeter and Koshland, PNAS (1981), doi:10.1073/pnas.78.11.6840.
The reduced model does not include transient dynamics or appreciable enzyme sequestration.
-/

namespace Coelestis.Biochemistry

open Set Filter Topology

/-- Forward minus reverse quasi-steady-state flux in units of the reverse capacity. -/
noncomputable def gkFlux (r j₁ j₂ x : ℝ) : ℝ :=
  r * ((1 - x) / (j₁ + (1 - x))) - x / (j₂ + x)

/-- Rationalized physical root of the steady-state quadratic. -/
noncomputable def gkResponse (r j₁ j₂ : ℝ) : ℝ :=
  let b := 1 - r + j₁ + r * j₂
  2 * (r * j₂) / (b + Real.sqrt (b ^ 2 + 4 * (r - 1) * (r * j₂)))

/-- Capacity ratio required for an interior modified fraction. -/
noncomputable def gkInput (j₁ j₂ x : ℝ) : ℝ :=
  (1 + j₁ / (1 - x)) / (1 + j₂ / x)

/-- Capacity ratio at 90% response divided by the ratio at 10% response. -/
noncomputable def gkResponseRatio (j₁ j₂ : ℝ) : ℝ :=
  gkInput j₁ j₂ (9 / 10) / gkInput j₁ j₂ (1 / 10)

private theorem gkFlux_strictAnti {r j₁ j₂ : ℝ} (hr : 0 < r) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    StrictAntiOn (gkFlux r j₁ j₂) (Icc 0 1) := by
  intro x hx y hy hxy
  have ha : (1 - y) / (j₁ + (1 - y)) < (1 - x) / (j₁ + (1 - x)) := by
    apply (div_lt_div_iff₀ (by linarith [hy.2]) (by linarith [hx.2])).2
    nlinarith [mul_pos hj₁ (sub_pos.mpr hxy)]
  have hb : x / (j₂ + x) < y / (j₂ + y) := by
    apply (div_lt_div_iff₀ (by linarith [hx.1]) (by linarith [hy.1])).2
    nlinarith [mul_pos hj₂ (sub_pos.mpr hxy)]
  unfold gkFlux
  linarith [mul_lt_mul_of_pos_left ha hr]

private theorem gkFlux_zero_iff {r j₁ j₂ x : ℝ} (hj₁ : 0 < j₁) (hj₂ : 0 < j₂)
    (hx : x ∈ Icc 0 1) :
    gkFlux r j₁ j₂ x = 0 ↔
      (r - 1) * x ^ 2 + (1 - r + j₁ + r * j₂) * x - r * j₂ = 0 := by
  have h₁ : 0 < j₁ + (1 - x) := by linarith [hx.2]
  have h₂ : 0 < j₂ + x := by linarith [hx.1]
  unfold gkFlux
  rw [sub_eq_zero, ← mul_div_assoc, div_eq_div_iff h₁.ne' h₂.ne']
  constructor <;> intro h <;> linear_combination -h

/-- The Goldbeter–Koshland response is the unique physical steady state. -/
theorem gk_response_unique (r j₁ j₂ : ℝ) (hr : 0 < r) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    gkResponse r j₁ j₂ ∈ Ioo 0 1 ∧
    ∀ x ∈ Icc 0 1, gkFlux r j₁ j₂ x = 0 ↔ x = gkResponse r j₁ j₂ := by
  have hcontinuous : ContinuousOn (gkFlux r j₁ j₂) (Icc 0 1) := by
    unfold gkFlux
    refine (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.add (continuousOn_const.sub continuousOn_id)) ?_)).sub
      (continuousOn_id.div (continuousOn_const.add continuousOn_id) ?_)
    · intro x hx
      change j₁ + (1 - x) ≠ 0
      exact ne_of_gt (by linarith [hx.2])
    · intro x hx
      change j₂ + x ≠ 0
      exact ne_of_gt (by linarith [hx.1])
  have hzero : 0 < gkFlux r j₁ j₂ 0 := by
    unfold gkFlux
    simp only [sub_zero, add_zero, zero_div, sub_zero]
    positivity
  have hone : gkFlux r j₁ j₂ 1 < 0 := by
    unfold gkFlux
    simp only [sub_self, add_zero, zero_div, mul_zero, zero_sub]
    exact neg_neg_of_pos (by positivity)
  obtain ⟨x, hx, hbalance⟩ :=
    intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcontinuous
      (show 0 ∈ Icc (gkFlux r j₁ j₂ 1) (gkFlux r j₁ j₂ 0) from ⟨hone.le, hzero.le⟩)
  have hx₀ : 0 < x := lt_of_le_of_ne hx.1 (fun h => hzero.ne' (h ▸ hbalance))
  have hx₁ : x < 1 := lt_of_le_of_ne hx.2 (fun h => hone.ne (h ▸ hbalance))
  let a := r - 1
  let b := 1 - r + j₁ + r * j₂
  let c := r * j₂
  have hp : a * x ^ 2 + b * x - c = 0 := (gkFlux_zero_iff hj₁ hj₂ hx).1 hbalance
  have hc : 0 < c := mul_pos hr hj₂
  have hderiv : 0 < 2 * a * x + b := by
    by_cases ha : 0 ≤ a
    · by_contra! h
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h hx₀.le, mul_nonneg ha (sq_nonneg x)]
    · have hp₁ : (1 - x) * (a * (1 + x) + b) = j₁ := by
        have he : a + b - c - j₁ = 0 := by dsimp [a, b, c]; ring
        linear_combination he - hp
      have hsign : 0 < a * (1 + x) + b := by
        by_contra! h
        linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx₁.le) h]
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge ha : a ≤ 0) (sub_nonpos.mpr hx₁.le)]
  have hdisc : b ^ 2 + 4 * a * c = (2 * a * x + b) ^ 2 := by
    linear_combination -4 * a * hp
  have hprod : x * (b + (2 * a * x + b)) = 2 * c := by
    linear_combination 2 * hp
  have hdenom : b + (2 * a * x + b) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hprod
    linarith
  have hresp : x = gkResponse r j₁ j₂ := by
    unfold gkResponse
    change x = 2 * c / (b + Real.sqrt (b ^ 2 + 4 * a * c))
    rw [hdisc, Real.sqrt_sq_eq_abs, abs_of_pos hderiv, eq_div_iff hdenom]
    exact hprod
  refine ⟨hresp ▸ ⟨hx₀, hx₁⟩, fun y hy => ⟨fun hyb => ?_, fun h => ?_⟩⟩
  · rw [← hresp]
    exact (gkFlux_strictAnti hr hj₁ hj₂).injOn hy hx (hyb.trans hbalance.symm)
  · rw [h, ← hresp, hbalance]

/-- Increasing the forward capacity ratio strictly increases the modified fraction. -/
theorem gk_response_strictMono (j₁ j₂ : ℝ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    StrictMonoOn (fun r => gkResponse r j₁ j₂) (Ioi 0) := by
  intro r hr s hs hrs
  obtain ⟨hx, hxr⟩ := gk_response_unique r j₁ j₂ hr hj₁ hj₂
  obtain ⟨hy, hys⟩ := gk_response_unique s j₁ j₂ hs hj₁ hj₂
  have hx' : gkResponse r j₁ j₂ ∈ Icc 0 1 := ⟨hx.1.le, hx.2.le⟩
  have hy' : gkResponse s j₁ j₂ ∈ Icc 0 1 := ⟨hy.1.le, hy.2.le⟩
  have hxr' := (hxr _ hx').2 rfl
  have hys' := (hys _ hy').2 rfl
  have hpos : 0 < (1 - gkResponse r j₁ j₂) / (j₁ + (1 - gkResponse r j₁ j₂)) := by
    have := sub_pos.mpr hx.2
    positivity
  have hincrease := mul_lt_mul_of_pos_right hrs hpos
  have hpositive : 0 < gkFlux s j₁ j₂ (gkResponse r j₁ j₂) := by
    unfold gkFlux at hxr' ⊢
    linarith
  by_contra! h
  exact hpositive.not_ge (hys' ▸ (gkFlux_strictAnti hs hj₁ hj₂).antitoneOn hy' hx' h)

/-- The inverse response is the capacity ratio needed to attain an interior fraction. -/
theorem gk_input_response (j₁ j₂ x : ℝ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂)
    (hx : x ∈ Ioo 0 1) :
    0 < gkInput j₁ j₂ x ∧ gkResponse (gkInput j₁ j₂ x) j₁ j₂ = x := by
  have hx₀ : 0 < x := hx.1
  have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
  have hpos : 0 < gkInput j₁ j₂ x := by unfold gkInput; positivity
  refine ⟨hpos, Eq.symm ?_⟩
  apply ((gk_response_unique _ j₁ j₂ hpos hj₁ hj₂).2 x ⟨hx.1.le, hx.2.le⟩).1
  have h₁ : 0 < j₁ + (1 - x) := by positivity
  have h₂ : 0 < j₂ + x := by positivity
  have h₃ : 0 < 1 + j₂ / x := by positivity
  unfold gkFlux gkInput
  field_simp
  ring

/-- At equal capacities the modified fraction depends on the ratio of Michaelis constants. -/
theorem gk_response_at_one (j₁ j₂ : ℝ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    gkResponse 1 j₁ j₂ = j₂ / (j₁ + j₂) := by
  have hsum : 0 < j₁ + j₂ := by positivity
  simp [gkResponse, Real.sqrt_sq_eq_abs, abs_of_pos hsum]
  field_simp
  ring

/-- Below the threshold, the response is bounded by a multiple of the reverse constant. -/
private theorem gk_response_le_below (r j₁ j₂ : ℝ) (hr : 0 < r) (hr₁ : r < 1)
    (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    gkResponse r j₁ j₂ ≤ r * j₂ / (1 - r) := by
  let x := gkResponse r j₁ j₂
  obtain ⟨hx, hb⟩ := gk_response_unique r j₁ j₂ hr hj₁ hj₂
  have hx' : x ∈ Icc 0 1 := ⟨hx.1.le, hx.2.le⟩
  have hp := (gkFlux_zero_iff hj₁ hj₂ hx').1 ((hb x hx').2 rfl)
  have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
  change x ≤ _
  apply (le_div_iff₀ (sub_pos.mpr hr₁)).2
  apply le_of_mul_le_mul_right _ hx₁
  nlinarith [mul_nonneg hx'.1 hj₁.le]

/-- Above the threshold, the distance from full modification is bounded by the forward constant. -/
private theorem gk_one_sub_response_le_above (r j₁ j₂ : ℝ) (hr₁ : 1 < r)
    (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    1 - gkResponse r j₁ j₂ ≤ j₁ / (r - 1) := by
  have hr : 0 < r := lt_trans zero_lt_one hr₁
  let x := gkResponse r j₁ j₂
  obtain ⟨hx, hb⟩ := gk_response_unique r j₁ j₂ hr hj₁ hj₂
  have hx' : x ∈ Icc 0 1 := ⟨hx.1.le, hx.2.le⟩
  have hp := (gkFlux_zero_iff hj₁ hj₂ hx').1 ((hb x hx').2 rfl)
  change 1 - x ≤ _
  apply (le_div_iff₀ (sub_pos.mpr hr₁)).2
  apply le_of_mul_le_mul_right _ (show 0 < x from hx.1)
  nlinarith [mul_nonneg (mul_nonneg hr.le hj₂.le) (sub_nonneg.mpr hx'.2)]

/-- Pointwise zero-order limit below the capacity threshold. -/
theorem gk_response_tendsto_zero (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) :
    Tendsto (fun j : ℝ × ℝ => gkResponse r j.1 j.2)
      (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 0) := by
  have hupper : Tendsto (fun j : ℝ × ℝ => r * j.2 / (1 - r))
      (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 0) := by
    have h : Continuous (fun j : ℝ × ℝ => r * j.2 / (1 - r)) := by fun_prop
    simpa using (h.continuousAt (x := (0, 0))).tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_const_nhds.squeeze' hupper ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with j hj
    exact ((gk_response_unique r j.1 j.2 hr hj.1 hj.2).1.1).le
  · filter_upwards [eventually_mem_nhdsWithin] with j hj
    exact gk_response_le_below r j.1 j.2 hr hr₁ hj.1 hj.2

/-- Pointwise zero-order limit above the capacity threshold. -/
theorem gk_response_tendsto_one (r : ℝ) (hr₁ : 1 < r) :
    Tendsto (fun j : ℝ × ℝ => gkResponse r j.1 j.2)
      (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 1) := by
  have hlower : Tendsto (fun j : ℝ × ℝ => 1 - j.1 / (r - 1))
      (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 1) := by
    have h : Continuous (fun j : ℝ × ℝ => 1 - j.1 / (r - 1)) := by fun_prop
    simpa using (h.continuousAt (x := (0, 0))).tendsto.mono_left nhdsWithin_le_nhds
  refine hlower.squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with j hj
    linarith [gk_one_sub_response_le_above r j.1 j.2 hr₁ hj.1 hj.2]
  · filter_upwards [eventually_mem_nhdsWithin] with j hj
    exact ((gk_response_unique r j.1 j.2 (lt_trans zero_lt_one hr₁) hj.1 hj.2).1.2).le

/-- The 90%/10% response ratio in the form of Equation 10 in Goldbeter and Koshland. -/
theorem gk_responseRatio_eq (j₁ j₂ : ℝ) (hj₁ : 0 < j₁) (hj₂ : 0 < j₂) :
    gkResponseRatio j₁ j₂ =
      81 * (j₁ + 1 / 10) * (j₂ + 1 / 10) / ((j₁ + 9 / 10) * (j₂ + 9 / 10)) := by
  unfold gkResponseRatio gkInput
  field_simp
  ring

/-- The 90%/10% response ratio tends to one in the zero-order limit. -/
theorem gk_responseRatio_tendsto_one :
    Tendsto (fun j : ℝ × ℝ => gkResponseRatio j.1 j.2)
      (𝓝[Ioi 0 ×ˢ Ioi 0] (0, 0)) (𝓝 1) := by
  have hin (x : ℝ) : ContinuousAt (fun j : ℝ × ℝ => gkInput j.1 j.2 x) (0, 0) := by
    have hn : Continuous (fun j : ℝ × ℝ => 1 + j.1 / (1 - x)) := by fun_prop
    have hd : Continuous (fun j : ℝ × ℝ => 1 + j.2 / x) := by fun_prop
    exact hn.continuousAt.div hd.continuousAt (by change 1 + (0 : ℝ) / x ≠ 0; simp)
  have hratio : ContinuousAt (fun j : ℝ × ℝ => gkResponseRatio j.1 j.2) (0, 0) :=
    (hin (9 / 10)).div (hin (1 / 10)) (by simp [gkInput])
  have hval : gkResponseRatio 0 0 = 1 := by simp [gkResponseRatio, gkInput]
  simpa only [hval] using hratio.tendsto.mono_left nhdsWithin_le_nhds

end Coelestis.Biochemistry
