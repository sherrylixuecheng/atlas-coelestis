import Coelestis.MaterialsResponse.StonerWohlfarthAstroidCriticalPoints
import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MR-16 · Global critical-point count for positive oblique fields

For positive reduced field components, the actual Stoner–Wohlfarth torque has
four, three or two zeros on one half-open period according as the field lies
inside, on or outside the astroid. The first and third quadrants each contain
one zero and the fourth has none. In the second quadrant the reciprocals of
sine and cosine give a scalar function with a unique minimum and two monotone
sides. Its minimum determines the count and identifies the on-astroid fold,
which is neither a local minimum nor a local maximum of the energy.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

open Set Real Stoodfast.Materials.Magnetism

noncomputable section

/-- The usual positive-oblique astroid criterion, equal to one at switching. -/
def swAstroidScore (hx hy : ℝ) : ℝ := hx ^ (2 / 3 : ℝ) + hy ^ (2 / 3 : ℝ)

private lemma sw_sin_pos_quadrant {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) : 0 < sin t :=
  sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, pi_pos])

private lemma sw_cos_pos_quadrant {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) : 0 < cos t :=
  cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩

private lemma sw_sin_lt_quadrant {s t : ℝ} (hs : s ∈ Ioo 0 (π / 2))
    (ht : t ∈ Ioo 0 (π / 2)) (hst : s < t) : sin s < sin t :=
  strictMonoOn_sin ⟨by linarith [hs.1, pi_pos], hs.2.le⟩
    ⟨by linarith [ht.1, pi_pos], ht.2.le⟩ hst

private lemma sw_cos_lt_quadrant {s t : ℝ} (hs : s ∈ Ioo 0 (π / 2))
    (ht : t ∈ Ioo 0 (π / 2)) (hst : s < t) : cos t < cos s :=
  strictAntiOn_cos ⟨hs.1.le, by linarith [hs.2, pi_pos]⟩
    ⟨ht.1.le, by linarith [ht.2, pi_pos]⟩ hst

private lemma sw_zero_between {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : Continuous f)
    (ha : f a < 0) (hb : 0 < f b) : ∃ t ∈ Ioo a b, f t = 0 := by
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc hab.le hf.continuousOn
    (show 0 ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hz⟩
  · intro h; rw [← h] at hz; exact ha.ne hz
  · intro h; rw [h] at hz; exact hb.ne' hz

private lemma sw_torque_continuous (hx hy : ℝ) : Continuous (swTorque hx hy) := by
  unfold swTorque
  fun_prop

private lemma sw_q1_unique (hx hy : ℝ) (hhx : 0 < hx) (hhy : 0 < hy) :
    ∃! t, t ∈ Ioo 0 (π / 2) ∧ swTorque hx hy t = 0 := by
  obtain ⟨t, ht, hz⟩ := sw_zero_between (half_pos pi_pos) (sw_torque_continuous hx hy)
    (by simpa [swTorque] using neg_neg_of_pos hhy) (by simpa [swTorque] using hhx)
  have hRewrite (z : ℝ) (hzI : z ∈ Ioo 0 (π / 2)) (hzT : swTorque hx hy z = 0) :
      sin z + hx * (sin z / cos z) = hy := by
    have hcos := sw_cos_pos_quadrant hzI
    unfold swTorque at hzT
    field_simp
    linarith
  have hMono : StrictMonoOn (fun z => sin z + hx * (sin z / cos z)) (Ioo 0 (π / 2)) := by
    intro s hs z hz hsz
    have hSin := sw_sin_lt_quadrant hs hz hsz
    have hCos := sw_cos_lt_quadrant hs hz hsz
    have hRatio := (div_lt_div_of_pos_right hSin (sw_cos_pos_quadrant hs)).trans_le
      (div_le_div_of_nonneg_left (sw_sin_pos_quadrant hz).le (sw_cos_pos_quadrant hz) hCos.le)
    exact add_lt_add hSin (mul_lt_mul_of_pos_left hRatio hhx)
  exact ⟨t, ⟨ht, hz⟩, fun z ⟨hzI, hzT⟩ => hMono.injOn hzI ht
    ((hRewrite z hzI hzT).trans (hRewrite t ht hz).symm)⟩

private lemma sw_q3_unique (hx hy : ℝ) (hhx : 0 < hx) (hhy : 0 < hy) :
    ∃! t, t ∈ Ioo 0 (π / 2) ∧ swTorque hx hy (t + π) = 0 := by
  have hCont : Continuous (fun t => -swTorque hx hy (t + π)) :=
    ((sw_torque_continuous hx hy).comp (continuous_id.add continuous_const)).neg
  obtain ⟨t, ht, hz⟩ := sw_zero_between (half_pos pi_pos) hCont
    (by simpa [swTorque, sin_add_pi, cos_add_pi] using neg_neg_of_pos hhy)
    (by simpa [swTorque, sin_add_pi, cos_add_pi] using hhx)
  have hRewrite (z : ℝ) (hzI : z ∈ Ioo 0 (π / 2)) (hzT : swTorque hx hy (z + π) = 0) :
      hx / cos z - hy / sin z = 1 := by
    have hs := sw_sin_pos_quadrant hzI
    have hc := sw_cos_pos_quadrant hzI
    simp only [swTorque, sin_add_pi, cos_add_pi] at hzT
    field_simp
    linarith
  have hMono : StrictMonoOn (fun z => hx / cos z - hy / sin z) (Ioo 0 (π / 2)) := by
    intro s hs z hz hsz
    have hSin := sw_sin_lt_quadrant hs hz hsz
    have hCos := sw_cos_lt_quadrant hs hz hsz
    exact sub_lt_sub
      (div_lt_div_of_pos_left hhx (sw_cos_pos_quadrant hz) hCos)
      (div_lt_div_of_pos_left hhy (sw_sin_pos_quadrant hs) hSin)
  have htZ : swTorque hx hy (t + π) = 0 := neg_eq_zero.mp hz
  exact ⟨t, ⟨ht, htZ⟩, fun z ⟨hzI, hzT⟩ => hMono.injOn hzI ht
    ((hRewrite z hzI hzT).trans (hRewrite t ht htZ).symm)⟩

private def swQ2Ratio (hx hy t : ℝ) : ℝ := hx / cos t + hy / sin t

private lemma sw_q2_torque (hx hy : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    swTorque hx hy (π - t) = sin t * cos t * (swQ2Ratio hx hy t - 1) := by
  have hs := sw_sin_pos_quadrant ht
  have hc := sw_cos_pos_quadrant ht
  simp only [swTorque, swQ2Ratio, sin_pi_sub, cos_pi_sub]
  field_simp [hs.ne', hc.ne']
  ring

private lemma sw_q2_root_iff (hx hy : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    swTorque hx hy (π - t) = 0 ↔ swQ2Ratio hx hy t = 1 := by
  rw [sw_q2_torque hx hy ht, mul_eq_zero,
    or_iff_right (mul_ne_zero (sw_sin_pos_quadrant ht).ne' (sw_cos_pos_quadrant ht).ne'),
    sub_eq_zero]

private lemma sw_q2_ratio_hasDerivAt (hx hy : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    HasDerivAt (swQ2Ratio hx hy)
      (hx * sin t / cos t ^ 2 - hy * cos t / sin t ^ 2) t := by
  have hs := sw_sin_pos_quadrant ht
  have hc := sw_cos_pos_quadrant ht
  have h := ((hasDerivAt_const t hx).div (hasDerivAt_cos t) hc.ne').add
    ((hasDerivAt_const t hy).div (hasDerivAt_sin t) hs.ne')
  exact h.congr_deriv (by ring)

private lemma sw_q2_ratio_deriv_mul (hx hy : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    deriv (swQ2Ratio hx hy) t * (cos t ^ 2 * sin t ^ 2) =
      hx * sin t ^ 3 - hy * cos t ^ 3 := by
  rw [(sw_q2_ratio_hasDerivAt hx hy ht).deriv]
  field_simp [(sw_sin_pos_quadrant ht).ne', (sw_cos_pos_quadrant ht).ne']

private lemma sw_q2_valley (hx hy : ℝ) (hhx : 0 < hx) (hhy : 0 < hy) :
    ∃ c ∈ Ioo 0 (π / 2),
      cos c = hx ^ (1 / 3 : ℝ) / √(swAstroidScore hx hy) ∧
      sin c = hy ^ (1 / 3 : ℝ) / √(swAstroidScore hx hy) ∧
      swQ2Ratio hx hy c = (√(swAstroidScore hx hy)) ^ 3 ∧
      StrictAntiOn (swQ2Ratio hx hy) (Ioc 0 c) ∧
      StrictMonoOn (swQ2Ratio hx hy) (Ico c (π / 2)) := by
  let a : ℝ := hx ^ (1 / 3 : ℝ)
  let b : ℝ := hy ^ (1 / 3 : ℝ)
  let r : ℝ := √(swAstroidScore hx hy)
  have ha : 0 < a := rpow_pos_of_pos hhx _
  have hb : 0 < b := rpow_pos_of_pos hhy _
  have ha3 : a ^ 3 = hx := cube_rpow_third hhx.le
  have hb3 : b ^ 3 = hy := cube_rpow_third hhy.le
  have hScore : swAstroidScore hx hy = a ^ 2 + b ^ 2 := by
    exact congrArg₂ (· + ·) (rpow_two_thirds hhx.le) (rpow_two_thirds hhy.le)
  have hr : 0 < r := sqrt_pos.mpr (by rw [hScore]; positivity)
  have hr2 : r ^ 2 = a ^ 2 + b ^ 2 := by
    change (√(swAstroidScore hx hy)) ^ 2 = _
    rw [hScore, sq_sqrt (by positivity)]
  have hcosPositive : 0 < a / r := div_pos ha hr
  have hcosLt : a / r < 1 := by
    apply (div_lt_one hr).mpr
    by_contra h
    have hle := mul_self_le_mul_self hr.le (le_of_not_gt h)
    nlinarith [sq_pos_of_pos hb]
  let c := arccos (a / r)
  have hc : c ∈ Ioo 0 (π / 2) := ⟨arccos_pos.mpr hcosLt, arccos_lt_pi_div_two.mpr hcosPositive⟩
  have hC : cos c = a / r := cos_arccos (by linarith) hcosLt.le
  have hS : sin c = b / r := by
    change sin (arccos (a / r)) = _
    rw [sin_arccos, show 1 - (a / r) ^ 2 = (b / r) ^ 2 by
      field_simp [hr.ne']; linarith [hr2], sqrt_sq (div_nonneg hb.le hr.le)]
  have hBalance : hx * sin c ^ 3 = hy * cos c ^ 3 := by
    rw [hC, hS, ← ha3, ← hb3]
    ring
  have hValue : swQ2Ratio hx hy c = r ^ 3 := by
    rw [swQ2Ratio, hC, hS, ← ha3, ← hb3]
    have hTermA : a ^ 3 / (a / r) = a ^ 2 * r := by
      rw [div_div_eq_mul_div, show a ^ 3 = a ^ 2 * a by ring, mul_right_comm, mul_div_cancel_right₀ _ ha.ne']
    have hTermB : b ^ 3 / (b / r) = b ^ 2 * r := by
      rw [div_div_eq_mul_div, show b ^ 3 = b ^ 2 * b by ring, mul_right_comm, mul_div_cancel_right₀ _ hb.ne']
    rw [hTermA, hTermB, ← add_mul, ← hr2]
    ring
  have hCont : ContinuousOn (swQ2Ratio hx hy) (Ioo 0 (π / 2)) :=
    (continuousOn_const.div continuous_cos.continuousOn
      (fun t ht => (sw_cos_pos_quadrant ht).ne')).add
      (continuousOn_const.div continuous_sin.continuousOn
        (fun t ht => (sw_sin_pos_quadrant ht).ne'))
  refine ⟨c, hc, hC, hS, hValue, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Ioc 0 c)
      (hCont.mono (fun t ht => ⟨ht.1, ht.2.trans_lt hc.2⟩))
    intro t ht
    rw [interior_Ioc] at ht
    have htQ : t ∈ Ioo 0 (π / 2) := ⟨ht.1, ht.2.trans hc.2⟩
    have hs := pow_lt_pow_left₀ (sw_sin_lt_quadrant htQ hc ht.2) (sw_sin_pos_quadrant htQ).le
      (by decide : 3 ≠ 0)
    have hcos := pow_lt_pow_left₀ (sw_cos_lt_quadrant htQ hc ht.2) (sw_cos_pos_quadrant hc).le
      (by decide : 3 ≠ 0)
    have hNum : hx * sin t ^ 3 - hy * cos t ^ 3 < 0 := by
      linarith [mul_lt_mul_of_pos_left hs hhx, mul_lt_mul_of_pos_left hcos hhy, hBalance]
    have hMul : deriv (swQ2Ratio hx hy) t * (cos t ^ 2 * sin t ^ 2) < 0 :=
      (sw_q2_ratio_deriv_mul hx hy htQ).trans_lt hNum
    exact lt_of_mul_lt_mul_right (by simpa only [zero_mul] using hMul)
      (mul_nonneg (sq_nonneg (cos t)) (sq_nonneg (sin t)))
  · apply strictMonoOn_of_deriv_pos (convex_Ico c (π / 2))
      (hCont.mono (fun t ht => ⟨hc.1.trans_le ht.1, ht.2⟩))
    intro t ht
    rw [interior_Ico] at ht
    have htQ : t ∈ Ioo 0 (π / 2) := ⟨hc.1.trans ht.1, ht.2⟩
    have hs := pow_lt_pow_left₀ (sw_sin_lt_quadrant hc htQ ht.1) (sw_sin_pos_quadrant hc).le
      (by decide : 3 ≠ 0)
    have hcos := pow_lt_pow_left₀ (sw_cos_lt_quadrant hc htQ ht.1) (sw_cos_pos_quadrant htQ).le
      (by decide : 3 ≠ 0)
    have hNum : 0 < hx * sin t ^ 3 - hy * cos t ^ 3 := by
      linarith [mul_lt_mul_of_pos_left hs hhx, mul_lt_mul_of_pos_left hcos hhy, hBalance]
    have hMul : 0 < deriv (swQ2Ratio hx hy) t * (cos t ^ 2 * sin t ^ 2) :=
      (sw_q2_ratio_deriv_mul hx hy htQ).symm ▸ hNum
    exact (mul_pos_iff_of_pos_right
      (mul_pos (sq_pos_of_pos (sw_cos_pos_quadrant htQ)) (sq_pos_of_pos (sw_sin_pos_quadrant htQ)))).mp hMul

private lemma sw_q2_count (hx hy : ℝ) (hhx : 0 < hx) (hhy : 0 < hy) :
    let S := {t : ℝ | t ∈ Ioo 0 (π / 2) ∧ swTorque hx hy (π - t) = 0}
    S.Finite ∧ S.ncard = if swAstroidScore hx hy < 1 then 2 else if swAstroidScore hx hy = 1 then 1 else 0 := by
  let S := {t : ℝ | t ∈ Ioo 0 (π / 2) ∧ swTorque hx hy (π - t) = 0}
  change S.Finite ∧ S.ncard =
    if swAstroidScore hx hy < 1 then 2 else if swAstroidScore hx hy = 1 then 1 else 0
  obtain ⟨c, hc, _, _, hValue, hLeft, hRight⟩ := sw_q2_valley hx hy hhx hhy
  have hRatio (t : ℝ) (ht : t ∈ S) : swQ2Ratio hx hy t = 1 :=
    (sw_q2_root_iff hx hy ht.1).mp ht.2
  have hMin (t : ℝ) (ht : t ∈ Ioo 0 (π / 2)) (hne : t ≠ c) : swQ2Ratio hx hy c < swQ2Ratio hx hy t := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hLeft ⟨ht.1, hlt.le⟩ ⟨hc.1, le_rfl⟩ hlt
    · exact hRight ⟨le_rfl, hc.2⟩ ⟨hgt.le, ht.2⟩ hgt
  by_cases hBelow : swAstroidScore hx hy < 1
  · have hSqrt : √(swAstroidScore hx hy) < 1 := by
      simpa only [sqrt_one] using sqrt_lt_sqrt (by unfold swAstroidScore; positivity : 0 ≤ swAstroidScore hx hy) hBelow
    have hBelowRatio : swQ2Ratio hx hy c < 1 := by
      rw [hValue, ← one_pow 3]
      exact pow_lt_pow_left₀ hSqrt (sqrt_nonneg _) (by decide : 3 ≠ 0)
    have hNegative : swTorque hx hy (π - c) < 0 := by
      rw [sw_q2_torque hx hy hc]
      exact mul_neg_of_pos_of_neg (mul_pos (sw_sin_pos_quadrant hc) (sw_cos_pos_quadrant hc))
        (sub_neg.mpr hBelowRatio)
    have hCont : Continuous (fun t => swTorque hx hy (π - t)) :=
      (sw_torque_continuous hx hy).comp (continuous_const.sub continuous_id)
    obtain ⟨s, hs, hsz⟩ := sw_zero_between hc.1 hCont.neg
      (by simpa [swTorque, sin_pi_sub, cos_pi_sub] using neg_neg_of_pos hhy) (neg_pos.mpr hNegative)
    obtain ⟨t, ht, htz⟩ := sw_zero_between hc.2 hCont hNegative
      (by simpa [swTorque, sin_pi_sub, cos_pi_sub] using hhx)
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.trans hc.2⟩, neg_eq_zero.mp hsz⟩
    have htS : t ∈ S := ⟨⟨hc.1.trans ht.1, ht.2⟩, htz⟩
    have hSet : S = {s, t} := by
      ext z
      constructor
      · intro hz
        have hEq := hRatio z hz
        rcases lt_or_ge z c with hlt | hge
        · have hzEq := hLeft.injOn ⟨hz.1.1, hlt.le⟩ ⟨hs.1, hs.2.le⟩ (hEq.trans (hRatio s hsS).symm)
          exact Or.inl hzEq
        · have hzEq := hRight.injOn ⟨hge, hz.1.2⟩ ⟨ht.1.le, ht.2⟩ (hEq.trans (hRatio t htS).symm)
          exact Or.inr hzEq
      · intro hz
        rcases (show z = s ∨ z = t from hz) with rfl | rfl
        · exact hsS
        · exact htS
    rw [hSet, ite_eq_left hBelow]
    exact ⟨(finite_singleton t).insert s, ncard_pair (hs.2.trans ht.1).ne⟩
  · by_cases hOn : swAstroidScore hx hy = 1
    · have hAt : swQ2Ratio hx hy c = 1 := by simp [hValue, hOn]
      have hSet : S = {c} := by
        ext t
        constructor
        · intro ht
          exact (not_ne_iff.mp fun hne => (hMin t ht.1 hne).ne (hAt.trans (hRatio t ht).symm))
        · rintro rfl
          exact ⟨hc, (sw_q2_root_iff hx hy hc).mpr hAt⟩
      rw [hSet, ite_eq_right hBelow, ite_eq_left hOn]
      exact ⟨finite_singleton c, ncard_singleton _⟩
    · have hAbove : 1 < swAstroidScore hx hy := lt_of_le_of_ne (le_of_not_gt hBelow) (Ne.symm hOn)
      have hSqrt : 1 < √(swAstroidScore hx hy) := by
        simpa only [sqrt_one] using sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hAbove
      have hAt : 1 < swQ2Ratio hx hy c := by
        rw [hValue, ← one_pow 3]
        exact pow_lt_pow_left₀ hSqrt (by norm_num) (by decide : 3 ≠ 0)
      have hSet : S = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr (fun t ht => ?_)
        by_cases htc : t = c
        · subst t; exact hAt.ne' (hRatio c ht)
        · exact (hAt.trans (hMin t ht.1 htc)).ne' (hRatio t ht)
      rw [hSet, ite_eq_right hBelow, ite_eq_right hOn]
      exact ⟨finite_empty, ncard_empty ℝ⟩

set_option maxHeartbeats 800000 in
/-- On one half-open rotation period the actual torque has 4, 3 or 2 critical
angles according as the positive oblique field is inside, on or outside the astroid. -/
theorem sw_critical_point_count (hx hy : ℝ) (hhx : 0 < hx) (hhy : 0 < hy) :
    {θ : ℝ | θ ∈ Ico 0 (2 * Real.pi) ∧ swTorque hx hy θ = 0}.ncard =
      if swAstroidScore hx hy < 1 then 4 else if swAstroidScore hx hy = 1 then 3 else 2 := by
  classical
  obtain ⟨p, ⟨hp, hpT⟩, hpUnique⟩ := sw_q1_unique hx hy hhx hhy
  obtain ⟨q, ⟨hq, hqT⟩, hqUnique⟩ := sw_q3_unique hx hy hhx hhy
  let S := {t : ℝ | t ∈ Ioo 0 (π / 2) ∧ swTorque hx hy (π - t) = 0}
  let Q := (fun t : ℝ => π - t) '' S
  obtain ⟨hSFinite, hSCount⟩ := sw_q2_count hx hy hhx hhy
  have hQFinite : Q.Finite := hSFinite.image _
  have hQCount : Q.ncard = S.ncard := ncard_image_of_injective S (by
    intro s t h
    linarith)
  have hQInterval (x : ℝ) (hxQ : x ∈ Q) : x ∈ Ioo (π / 2) π := by
    obtain ⟨t, ht, rfl⟩ := hxQ
    exact ⟨by linarith [ht.1.2], by linarith [ht.1.1]⟩
  have hAxes (θ : ℝ) (hT : swTorque hx hy θ = 0) :
      θ ≠ 0 ∧ θ ≠ π / 2 ∧ θ ≠ π ∧ θ ≠ π / 2 + π := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact (neg_neg_of_pos hhy).ne (by simpa [swTorque] using hT)
    · exact hhx.ne' (by simpa [swTorque] using hT)
    · exact hhy.ne' (by simpa [swTorque] using hT)
    · exact (neg_neg_of_pos hhx).ne (by simpa [swTorque, sin_add_pi, cos_add_pi] using hT)
  have hQ4 (θ : ℝ) (hθ : θ ∈ Ioo (π / 2 + π) (2 * π)) : swTorque hx hy θ < 0 := by
    let t : ℝ := 2 * π - θ
    have ht : t ∈ Ioo 0 (π / 2) := ⟨by dsimp [t]; linarith [hθ.2], by dsimp [t]; linarith [hθ.1]⟩
    have hs := sw_sin_pos_quadrant ht
    have hc := sw_cos_pos_quadrant ht
    rw [show θ = 2 * π - t by dsimp [t]; ring]
    simp only [swTorque, sin_two_pi_sub, cos_two_pi_sub]
    nlinarith [mul_pos hs hc, mul_pos hhx hs, mul_pos hhy hc]
  have hSet : {θ : ℝ | θ ∈ Ico 0 (2 * π) ∧ swTorque hx hy θ = 0} = insert p (insert (q + π) Q) := by
    ext θ
    change (θ ∈ Ico 0 (2 * π) ∧ swTorque hx hy θ = 0) ↔ θ = p ∨ θ = q + π ∨ θ ∈ Q
    constructor
    · rintro ⟨hθI, hθT⟩
      obtain ⟨hNo0, hNoHalf, hNoPi, hNoThree⟩ := hAxes θ hθT
      by_cases hFirst : θ < π / 2
      · have hFirstI : θ ∈ Ioo 0 (π / 2) := ⟨lt_of_le_of_ne hθI.1 hNo0.symm, hFirst⟩
        exact Or.inl (hpUnique θ ⟨hFirstI, hθT⟩)
      by_cases hSecond : θ < π
      · have hLower : π / 2 < θ := lt_of_le_of_ne (le_of_not_gt hFirst) hNoHalf.symm
        have hSecondI : π - θ ∈ Ioo 0 (π / 2) := ⟨sub_pos.mpr hSecond, by linarith only [hLower]⟩
        have hSecondT : swTorque hx hy (π - (π - θ)) = 0 := by
          simpa only [sub_sub_cancel] using hθT
        exact Or.inr (Or.inr ⟨π - θ, ⟨hSecondI, hSecondT⟩, sub_sub_cancel _ _⟩)
      by_cases hThird : θ < π / 2 + π
      · have hLower : π < θ := lt_of_le_of_ne (le_of_not_gt hSecond) hNoPi.symm
        have hThirdI : θ - π ∈ Ioo 0 (π / 2) := ⟨sub_pos.mpr hLower, sub_lt_iff_lt_add.mpr hThird⟩
        have hThirdT : swTorque hx hy ((θ - π) + π) = 0 := by
          simpa only [sub_add_cancel] using hθT
        have hUnique := hqUnique (θ - π) ⟨hThirdI, hThirdT⟩
        exact Or.inr (Or.inl (sub_eq_iff_eq_add.mp hUnique))
      · have hLower : π / 2 + π < θ := lt_of_le_of_ne (le_of_not_gt hThird) hNoThree.symm
        exact ((hQ4 θ ⟨hLower, hθI.2⟩).ne hθT).elim
    · rintro (rfl | rfl | hθQ)
      · exact ⟨⟨hp.1.le, by linarith only [hp.2, pi_pos]⟩, hpT⟩
      · exact ⟨⟨by linarith only [hq.1, pi_pos], by linarith only [hq.2, pi_pos]⟩, hqT⟩
      · obtain ⟨t, ht, rfl⟩ := hθQ
        have htI : t ∈ Ioo 0 (π / 2) := ht.1
        exact ⟨⟨by linarith only [htI.2, pi_pos], by linarith only [htI.1, pi_pos]⟩, ht.2⟩
  have hqN : q + π ∉ Q := fun h => by linarith only [(hQInterval _ h).2, hq.1]
  have hpN : p ∉ insert (q + π) Q := by
    rintro (h | h)
    · linarith only [h, hp.2, hq.1, pi_pos]
    · linarith only [(hQInterval _ h).1, hp.2]
  rw [hSet, ncard_insert_of_notMem hpN (hQFinite.insert _), ncard_insert_of_notMem hqN hQFinite,
    hQCount, hSCount]
  split_ifs <;> decide

/-- At a positive oblique astroid field the second-quadrant critical point is
unique and degenerate, and is neither a local minimum nor a local maximum. -/
theorem sw_oblique_astroid_fold (hx hy : ℝ) (hhx : 0 < hx) (hhy : 0 < hy)
    (hScore : swAstroidScore hx hy = 1) :
    ∃ θ ∈ Ioo (Real.pi / 2) Real.pi,
      swTorque hx hy θ = 0 ∧ swStiffness hx hy θ = 0 ∧
      (∀ ζ ∈ Ioo (Real.pi / 2) Real.pi, swTorque hx hy ζ = 0 → ζ = θ) ∧
      ¬ IsLocalMin (swEnergy hx hy) θ ∧ ¬ IsLocalMax (swEnergy hx hy) θ := by
  obtain ⟨c, hc, hC, hS, hVal, hLeft, hRight⟩ := sw_q2_valley hx hy hhx hhy
  have hcVal : swQ2Ratio hx hy c = 1 := by simpa [hScore] using hVal
  have hθ : π - c ∈ Ioo (π / 2) π := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  have hCos : cos (π - c) = -(hx ^ (1 / 3 : ℝ)) := by
    rw [cos_pi_sub, hC, hScore, sqrt_one, div_one]
  have hSin : sin (π - c) = hy ^ (1 / 3 : ℝ) := by
    rw [sin_pi_sub, hS, hScore, sqrt_one, div_one]
  have hFieldX : hx = -cos (π - c) ^ 3 := by
    calc
      hx = (hx ^ (1 / 3 : ℝ)) ^ 3 := (cube_rpow_third hhx.le).symm
      _ = -cos (π - c) ^ 3 := by rw [hCos]; ring
  have hFieldY : hy = sin (π - c) ^ 3 := by rw [hSin, cube_rpow_third hhy.le]
  have hDeg := (sw_degenerate_iff hx hy (π - c)).mpr ⟨hFieldX, hFieldY⟩
  have hOblique : sin (π - c) * cos (π - c) ≠ 0 := by
    rw [sin_pi_sub, cos_pi_sub]
    exact mul_ne_zero (sw_sin_pos_quadrant hc).ne' (neg_ne_zero.mpr (sw_cos_pos_quadrant hc).ne')
  refine ⟨π - c, hθ, hDeg.1, hDeg.2, ?_, ?_, ?_⟩
  · intro ζ hζ hζT
    let t := π - ζ
    have ht : t ∈ Ioo 0 (π / 2) := ⟨by dsimp [t]; linarith [hζ.2], by dsimp [t]; linarith [hζ.1]⟩
    have htT : swTorque hx hy (π - t) = 0 := by simpa [t] using hζT
    have htVal := (sw_q2_root_iff hx hy ht).mp htT
    have htEq : t = c := by
      rcases le_total t c with h | h
      · exact hLeft.injOn ⟨ht.1, h⟩ ⟨hc.1, le_rfl⟩ (htVal.trans hcVal.symm)
      · exact hRight.injOn ⟨h, ht.2⟩ ⟨le_rfl, hc.2⟩ (htVal.trans hcVal.symm)
    dsimp [t] at htEq
    linarith
  · rw [hFieldX, hFieldY]
    exact sw_astroid_not_isLocalMin (π - c) hOblique
  · rw [hFieldX, hFieldY]
    exact sw_astroid_not_isLocalMax (π - c) hOblique

end
end Coelestis.MaterialsResponse
