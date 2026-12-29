import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# CD-39 · Local gap edge in the repulsive delta-comb model

For the dimensionless wave number x = ka and positive delta-barrier strength P,
use the reduced Kronig–Penney discriminant cos x + P sin x / x. The band
condition is |discriminant| ≤ 1. At x = π the discriminant is −1 and has
strictly negative derivative, giving a band arbitrarily close on the left and
a forbidden interval on the right. The transfer law itself is outside this
module; every gap edge `x = nπ` and the upper edge of each gap are in the
appended CD-39 restore section.
-/

namespace Coelestis.CondensedMatter

open Filter Topology

/-- Half the transfer trace for the reduced delta-comb band condition. -/
noncomputable def deltaCombDiscriminant (P x : ℝ) : ℝ :=
  Real.cos x + P * (Real.sin x / x)

/-- A repulsive comb has an allowed interval immediately below π and a gap above π. -/
theorem delta_comb_first_gap_edge {P : ℝ} (hP : 0 < P) :
    deltaCombDiscriminant P Real.pi = -1 ∧
    (∀ᶠ x in 𝓝[<] Real.pi, |deltaCombDiscriminant P x| < 1) ∧
    (∀ᶠ x in 𝓝[>] Real.pi, 1 < |deltaCombDiscriminant P x|) := by
  have hEdge : deltaCombDiscriminant P Real.pi = -1 := by simp [deltaCombDiscriminant]
  have hSlope : HasDerivAt (deltaCombDiscriminant P) (-P / Real.pi) Real.pi := by
    have hDiv := (Real.hasDerivAt_sin Real.pi).div (hasDerivAt_id Real.pi) Real.pi_ne_zero
    convert (Real.hasDerivAt_cos Real.pi).add (hDiv.const_mul P) using 1
    · rfl
    · simp [Real.sin_pi, Real.cos_pi]
      field_simp [Real.pi_ne_zero]
  have hNeg : -P / Real.pi < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hP) Real.pi_pos
  have hNear := hSlope.tendsto_slope.eventually (eventually_lt_nhds hNeg)
  have hTop : ∀ᶠ x in 𝓝 Real.pi, deltaCombDiscriminant P x < 1 :=
    hSlope.continuousAt.eventually (eventually_lt_nhds (by rw [hEdge]; norm_num))
  refine ⟨hEdge, ?_, ?_⟩
  · filter_upwards [hNear.filter_mono (nhdsLT_le_nhdsNE _), self_mem_nhdsWithin,
      hTop.filter_mono nhdsWithin_le_nhds] with x hs (hx : x < Real.pi) hu
    rw [slope_def_field, hEdge] at hs
    rcases div_neg_iff.mp hs with hp | hn
    · exact abs_lt.mpr ⟨by linarith [hp.1], hu⟩
    · linarith [hn.2]
  · filter_upwards [hNear.filter_mono (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin]
      with x hs (hx : Real.pi < x)
    rw [slope_def_field, hEdge] at hs
    rcases div_neg_iff.mp hs with hp | hn
    · linarith [hp.2]
    · have hneg : deltaCombDiscriminant P x < 0 := by linarith [hn.1]
      rw [abs_of_neg hneg]
      linarith [hn.1]

/-! ### CD-39 restore (appended 2026-12-25, Claude Opus 5.5 medium): every gap edge

For `n ≥ 1` the discriminant equals `(-1)ⁿ` at `x = nπ`, the band reaches `nπ` from the left,
and on `(nπ, (n+1)π)` there is a single upper edge `b`: the gap is exactly `(nπ, b)` and the
whole interval `(b, (n+1)π)` is allowed. Writing `x = nπ + t`, the discriminant is
`(-1)ⁿ (cos t + P sin t/(nπ+t))` and `cos t + P sin t/(nπ+t) - 1 = 2 sin(t/2) h(t)` with
`h(t) = P cos(t/2)/(nπ+t) - sin(t/2)` strictly decreasing from `P/(nπ) > 0` to `-1`.
-/

/-- The discriminant just above `nπ`. -/
private lemma deltaComb_add_nat_mul_pi (P : ℝ) (n : ℕ) (t : ℝ) :
    deltaCombDiscriminant P (n * Real.pi + t) =
      (-1) ^ n * (Real.cos t + P * (Real.sin t / (n * Real.pi + t))) := by
  have hc : Real.cos (n * Real.pi + t) = (-1) ^ n * Real.cos t := by
    rw [add_comm]; exact Real.cos_add_nat_mul_pi t n
  have hs : Real.sin (n * Real.pi + t) = (-1) ^ n * Real.sin t := by
    rw [add_comm]; exact Real.sin_add_nat_mul_pi t n
  unfold deltaCombDiscriminant
  rw [hc, hs]
  ring

/-- The discriminant just below `nπ`. -/
private lemma deltaComb_nat_mul_pi_sub (P : ℝ) (n : ℕ) (t : ℝ) :
    deltaCombDiscriminant P (n * Real.pi - t) =
      (-1) ^ n * (Real.cos t - P * (Real.sin t / (n * Real.pi - t))) := by
  unfold deltaCombDiscriminant
  rw [Real.cos_nat_mul_pi_sub, Real.sin_nat_mul_pi_sub]
  ring

/-- Every gap of the repulsive delta comb: for `n ≥ 1` the discriminant is `(-1)ⁿ` at `nπ`, the
band condition holds immediately to the left of `nπ`, and there is an upper gap edge
`b ∈ (nπ, (n+1)π)` with discriminant `(-1)ⁿ` such that `(nπ, b)` is forbidden and
`(b, (n+1)π)` is allowed. -/
theorem delta_comb_gap_edges {P : ℝ} (hP : 0 < P) (n : ℕ) (hn : 0 < n) :
    deltaCombDiscriminant P (n * Real.pi) = (-1) ^ n ∧
    (∀ᶠ x in 𝓝[<] ((n : ℝ) * Real.pi), |deltaCombDiscriminant P x| < 1) ∧
    ∃ b : ℝ, (n : ℝ) * Real.pi < b ∧ b < ((n : ℝ) + 1) * Real.pi ∧
      deltaCombDiscriminant P b = (-1) ^ n ∧
      (∀ x ∈ Set.Ioo ((n : ℝ) * Real.pi) b, 1 < |deltaCombDiscriminant P x|) ∧
      (∀ x ∈ Set.Ioo b (((n : ℝ) + 1) * Real.pi), |deltaCombDiscriminant P x| < 1) := by
  set m : ℝ := (n : ℝ) * Real.pi with hmdef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  have hm : Real.pi ≤ m := by nlinarith
  have hs : |((-1 : ℝ) ^ n)| = 1 := by simp
  have hss : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have habs (y : ℝ) : |(-1 : ℝ) ^ n * y| = |y| := by rw [abs_mul, hs, one_mul]
  have hEdge : deltaCombDiscriminant P m = (-1) ^ n := by
    have := deltaComb_add_nat_mul_pi P n 0
    simpa [hmdef] using this
  refine ⟨hEdge, ?_, ?_⟩
  · -- left of `nπ`: `0 < (-1)ⁿ D < 1`
    have hm0 : m ≠ 0 := by linarith
    have hcont : ContinuousAt (deltaCombDiscriminant P) m := by
      unfold deltaCombDiscriminant
      exact Real.continuous_cos.continuousAt.add
        ((Real.continuous_sin.continuousAt.div continuousAt_id hm0).const_mul P)
    have hcm : ContinuousAt (fun x => (-1 : ℝ) ^ n * deltaCombDiscriminant P x) m :=
      continuousAt_const.mul hcont
    have hpos : ∀ᶠ x in 𝓝 m, 0 < (-1) ^ n * deltaCombDiscriminant P x :=
      hcm.eventually (eventually_gt_nhds
        (show (0 : ℝ) < (-1) ^ n * deltaCombDiscriminant P m by rw [hEdge, hss]; norm_num))
    filter_upwards [hpos.filter_mono nhdsWithin_le_nhds,
      Ioo_mem_nhdsLT (show m - Real.pi < m by linarith)] with x hx hxI
    set t := m - x with ht
    have ht0 : 0 < t := by linarith [hxI.2]
    have htπ : t < Real.pi := by linarith [hxI.1]
    have hxe : x = m - t := by ring
    have hval : deltaCombDiscriminant P x =
        (-1) ^ n * (Real.cos t - P * (Real.sin t / (m - t))) := by
      rw [hxe]; exact deltaComb_nat_mul_pi_sub P n t
    have hsD : (-1) ^ n * deltaCombDiscriminant P x =
        Real.cos t - P * (Real.sin t / (m - t)) := by
      rw [hval, ← mul_assoc, hss, one_mul]
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
    have hden : 0 < m - t := by linarith
    have hterm : 0 < P * (Real.sin t / (m - t)) := by positivity
    have hlt : (-1) ^ n * deltaCombDiscriminant P x < 1 := by
      rw [hsD]; linarith [Real.cos_le_one t]
    rw [← habs]
    exact abs_lt.mpr ⟨by linarith, hlt⟩
  · -- the upper edge
    let h : ℝ → ℝ := fun t => P * Real.cos (t / 2) / (m + t) - Real.sin (t / 2)
    have hcont : ContinuousOn h (Set.Icc 0 Real.pi) := by
      show ContinuousOn (fun t => P * Real.cos (t / 2) / (m + t) - Real.sin (t / 2)) _
      refine ContinuousOn.sub (ContinuousOn.div
        (continuous_const.mul (Real.continuous_cos.comp (continuous_id.div_const 2))).continuousOn
        (continuous_const.add continuous_id).continuousOn ?_)
        (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn
      intro t ht
      have := ht.1
      change m + t ≠ 0
      exact ne_of_gt (by linarith)
    have h0 : 0 < h 0 := by
      simp only [h, zero_div, Real.cos_zero, Real.sin_zero, add_zero, mul_one, sub_zero]
      positivity
    have hπv : h Real.pi = -1 := by
      simp [h, Real.cos_pi_div_two, Real.sin_pi_div_two]
    obtain ⟨c, hc, hhc⟩ := intermediate_value_Ioo' hπ.le hcont
      (show (0 : ℝ) ∈ Set.Ioo (h Real.pi) (h 0) by rw [hπv]; exact ⟨by norm_num, h0⟩)
    have hanti : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ Real.pi → h t₂ < h t₁ := by
      intro t₁ t₂ h1 h12 h2
      have hsin : Real.sin (t₁ / 2) < Real.sin (t₂ / 2) :=
        Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      have hcos : Real.cos (t₂ / 2) ≤ Real.cos (t₁ / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
      have hcos0 : 0 ≤ Real.cos (t₂ / 2) :=
        Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
      have hfrac : P * Real.cos (t₂ / 2) / (m + t₂) ≤ P * Real.cos (t₁ / 2) / (m + t₁) := by
        apply div_le_div₀ (mul_nonneg hP.le (hcos0.trans hcos)) (by gcongr) (by linarith) (by linarith)
      simp only [h]
      linarith
    have hident : ∀ t : ℝ, Real.cos t + P * (Real.sin t / (m + t)) - 1 =
        2 * Real.sin (t / 2) * h t := by
      intro t
      have hc2 := Real.cos_two_mul (t / 2)
      have hs2 := Real.sin_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at hc2 hs2
      have hpy := Real.sin_sq_add_cos_sq (t / 2)
      simp only [h]
      rw [hc2, hs2]
      linear_combination 2 * hpy
    have hsinhalf : ∀ t : ℝ, 0 < t → t < Real.pi → 0 < Real.sin (t / 2) := fun t h0 h1 =>
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    refine ⟨m + c, by linarith [hc.1], by linarith [hc.2], ?_, ?_, ?_⟩
    · rw [deltaComb_add_nat_mul_pi P n c, ← hmdef]
      have := hident c
      rw [hhc, mul_zero] at this
      rw [show Real.cos c + P * (Real.sin c / (m + c)) = 1 by linarith, mul_one]
    · intro x hx
      set t := x - m with ht
      have ht0 : 0 < t := by linarith [hx.1]
      have htc : t < c := by linarith [hx.2]
      have hxe : x = m + t := by ring
      rw [hxe, deltaComb_add_nat_mul_pi P n t, ← hmdef, habs]
      have hgt := hanti t c ht0.le htc hc.2.le
      rw [hhc] at hgt
      have := hident t
      have hprod : 0 < 2 * Real.sin (t / 2) * h t := by
        have := hsinhalf t ht0 (by linarith [hc.2]); positivity
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · intro x hx
      set t := x - m with ht
      have htc : c < t := by linarith [hx.1]
      have htπ : t < Real.pi := by
        have := hx.2; linarith
      have ht0 : 0 < t := by linarith [hc.1]
      have hxe : x = m + t := by ring
      rw [hxe, deltaComb_add_nat_mul_pi P n t, ← hmdef, habs]
      have hlt := hanti c t hc.1.le htc htπ.le
      rw [hhc] at hlt
      have hprod : 2 * Real.sin (t / 2) * h t < 0 := by
        have := hsinhalf t ht0 htπ
        exact mul_neg_of_pos_of_neg (by positivity) hlt
      have hid := hident t
      have hcos : -1 < Real.cos t := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi ht0.le le_rfl htπ
        rwa [Real.cos_pi] at this
      have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
      have hden : 0 < m + t := by linarith
      have hterm : 0 < P * (Real.sin t / (m + t)) := by positivity
      exact abs_lt.mpr ⟨by linarith, by linarith⟩

end Coelestis.CondensedMatter
