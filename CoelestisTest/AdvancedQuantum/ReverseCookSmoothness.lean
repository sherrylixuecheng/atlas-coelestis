import Coelestis.AdvancedQuantum.ReverseCookSmoothness

/-! # QA-59 tests

`reverseCook_complete_of_smoothness` with every hypothesis discharged, for the identity and for
the reflection `x ↦ -x` as comparison dynamics, with zero interaction factors (`F = G = 0`,
`C = 0`, `D = S = ℂ`); `reverseCook_cauchy_of_smoothness` on a constant orbit and, at the end of
the file, with non-zero interaction factors `F v = v · 1_{(0,1]}`, `G = 1_{(0,1]}`. -/

set_option autoImplicit false
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology ENNReal

namespace Coelestis.AdvancedQuantum

example :
    Set.range ((LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry) = (Set.univ : Set ℂ) := by
  let A : ℝ → ℂ ≃ₗᵢ[ℂ] ℂ := fun _ => LinearIsometryEquiv.refl ℂ ℂ
  let F : ℂ → ℝ → ℂ := fun _ _ => 0
  exact reverseCook_complete_of_smoothness A (LinearIsometryEquiv.refl ℂ ℂ).toLinearIsometry
    (fun _ => tendsto_const_nhds) (D := univ) (S := univ) (by simp) (by simp)
    F F 0 le_rfl (by simp [F]) (by simp [F])
    (by simp [F]) (by simp [F, A])

/-- Reflected comparison dynamics `A t = -1`: the range criterion still gives all of `ℂ`. -/
example :
    Set.range ((LinearIsometryEquiv.neg ℂ : ℂ ≃ₗᵢ[ℂ] ℂ).toLinearIsometry) = (Set.univ : Set ℂ) := by
  let A : ℝ → ℂ ≃ₗᵢ[ℂ] ℂ := fun _ => LinearIsometryEquiv.neg ℂ
  let F : ℂ → ℝ → ℂ := fun _ _ => 0
  exact reverseCook_complete_of_smoothness A (LinearIsometryEquiv.neg ℂ).toLinearIsometry
    (fun _ => tendsto_const_nhds) (D := univ) (S := univ) (by simp) (by simp)
    F F 0 le_rfl (by simp [F]) (by simp [F])
    (by simp [F]) (by simp [F, A])

/-- The Cauchy criterion on the constant orbit `u t = 1`. -/
example : CauchySeq (fun _ : ℝ => (1 : ℂ)) := by
  let F : ℂ → ℝ → ℂ := fun _ _ => 0
  exact reverseCook_cauchy_of_smoothness (fun _ => (1 : ℂ)) F (fun _ => 0) 0 le_rfl
    (by simp [F]) (by simp) (by simp [F]) (by simp [F])

/-- Known answer: the reflection sends `-2` to `2`. -/
example : (LinearIsometryEquiv.neg ℂ : ℂ ≃ₗᵢ[ℂ] ℂ) (-2) = 2 := by simp

/-! ### Non-zero interaction factors

Take `E = H = ℂ`, `G = 1_{(0,1]}` and `F v = v · 1_{(0,1]}`. Both are square integrable, the
uniform estimate holds with `C = 1`, and the Duhamel identity holds for the comparison orbit
`u t = min t 1`, whose increments `min t 1 - min s 1` are non-zero for `0 < s < t ≤ 1`. -/

private noncomputable def unitInd : ℝ → ℂ := (Ioc (0 : ℝ) 1).indicator fun _ => 1

private lemma unitInd_memLp : MemLp unitInd 2 (volume.restrict (Ioi 0)) :=
  MemLp.restrict (Ioi 0)
    (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (1 : ℂ) (Or.inr measure_Ioc_lt_top.ne))

private lemma unitInd_bound (v : ℂ) :
    Real.sqrt (∫ t in Ioi (0 : ℝ), ‖v * unitInd t‖ ^ 2) ≤ 1 * ‖v‖ := by
  have hpt : (fun t => ‖v * unitInd t‖ ^ 2) = (Ioc (0 : ℝ) 1).indicator fun _ => ‖v‖ ^ 2 := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1 <;> simp [unitInd, ht]
  rw [hpt, integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply
    measurableSet_Ioc, Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self,
    Real.volume_real_Ioc_of_le zero_le_one, smul_eq_mul, sub_zero, one_mul,
    Real.sqrt_sq (norm_nonneg v), one_mul]

private lemma minOne_increment {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    max (min 1 t - max 0 s) 0 = min t 1 - min s 1 := by
  rw [max_eq_right hs.le]
  rcases le_total t 1 with h2 | h2
  · rw [min_eq_right h2, min_eq_left h2, min_eq_left (hst.trans h2)]
    exact max_eq_left (by linarith)
  · rw [min_eq_left h2, min_eq_right h2]
    rcases le_total s 1 with h1 | h1
    · rw [min_eq_left h1]
      exact max_eq_left (by linarith)
    · rw [min_eq_right h1, max_eq_right (by linarith)]
      ring

/-- Non-vacuity of `reverseCook_cauchy_of_smoothness` with non-zero `F`, `G` and `C = 1`. -/
example : CauchySeq (fun t : ℝ => ((min t 1 : ℝ) : ℂ)) := by
  refine reverseCook_cauchy_of_smoothness (fun t : ℝ => ((min t 1 : ℝ) : ℂ))
    (fun v r => v * unitInd r) unitInd 1 zero_le_one (fun v => unitInd_memLp.const_mul v)
    unitInd_memLp unitInd_bound ?_
  intro v s t hs hst
  have hpt : (fun r => ⟪v * unitInd r, unitInd r⟫_ℂ) =
      (Ioc (0 : ℝ) 1).indicator fun _ => (starRingEnd ℂ) v := by
    funext r
    by_cases hr : r ∈ Ioc (0 : ℝ) 1 <;> simp [unitInd, hr, RCLike.inner_apply]
  rw [hpt, integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply
    measurableSet_Ioc, Set.Ioc_inter_Ioc, Real.volume_real_Ioc, RCLike.inner_apply]
  have key : max (((1 : ℝ) ⊓ t) - ((0 : ℝ) ⊔ s)) 0 = min t 1 - min s 1 :=
    minOne_increment hs hst
  rw [key, Complex.real_smul, Complex.ofReal_sub]

end Coelestis.AdvancedQuantum
