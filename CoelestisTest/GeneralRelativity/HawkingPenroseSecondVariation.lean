import Coelestis.GeneralRelativity.HawkingPenroseSecondVariation

/-!
# GR-45 · Second variation of proper time checks

Known answers: in flat space (`k = 0`) every segment of the geodesic maximizes proper time among
the admissible variations, and for the tent `η = t (1 - t)` on `[0, 1]` the second variation is
`τ''(0) = -∫₀¹ (1 - 2t)² = -1/3`. With unit tidal curvature the segment `[0, 5]`, which passes the
conjugate point `π`, is not a local maximum. A witness on `ℝ` shows that all hypotheses of the
incompleteness theorem hold together.
-/

namespace Coelestis.GeneralRelativity.Test

open Set Coelestis.GeneralRelativity

/-- Flat curvature: `τ(ε) ≤ c - a = τ(0)` for every variation, so local maximality holds. -/
theorem jacobiProperTimeLocalMax_flat {a c : ℝ} (hac : a ≤ c) :
    JacobiProperTimeLocalMax (fun _ => 0) a c := by
  intro η η' _
  refine Filter.Eventually.of_forall fun ε => ?_
  rw [jacobiProperTime_zero]
  unfold jacobiProperTime
  by_cases hInt : IntervalIntegrable
      (fun t => Real.sqrt (1 + (fun _ => (0 : ℝ)) t * (ε * η t) ^ 2 - (ε * η' t) ^ 2))
      MeasureTheory.volume a c
  · calc _ ≤ ∫ _ in a..c, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hac hInt intervalIntegrable_const fun t _ =>
            Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (ε * η' t)])
      _ = c - a := by simp
  · rw [intervalIntegral.integral_undef hInt]; linarith

/-- The tent variation `t (1 - t)` on `[0, 1]` is admissible. -/
theorem tent_admissible :
    JacobiAdmissibleVariation 0 1 (fun t => t * (1 - t)) (fun t => 1 - 2 * t) := by
  refine ⟨(by fun_prop : Continuous fun t : ℝ => t * (1 - t)).continuousOn, by norm_num,
    by norm_num, ⟨∅, fun t _ _ => ⟨?_, by fun_prop⟩⟩, ⟨1, fun t ht => ?_⟩⟩
  · have := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)
    convert this using 1
    ring
  · exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Known answer: the flat index form of the tent is `∫₀¹ (1 - 2t)² = 1/3`. -/
theorem tent_indexForm_flat :
    jacobiIndexForm (fun _ => 0) 0 1 (fun t => t * (1 - t)) (fun t => 1 - 2 * t) = 1 / 3 := by
  unfold jacobiIndexForm
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => -(1 - 2 * t) ^ 3 / 6) ((1 - 2 * x) ^ 2 - 0 * (x * (1 - x)) ^ 2) x := by
    intro x _
    have := ((((hasDerivAt_id' x).const_mul 2).const_sub 1).pow 3).neg.div_const 6
    convert this using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (by
    apply Continuous.intervalIntegrable; fun_prop)]
  norm_num

/-- Known answer: the second variation of proper time for the tent in flat space is `-1/3`. -/
example :
    deriv (deriv (jacobiProperTime (fun _ => 0) 0 1 (fun t => t * (1 - t))
      (fun t => 1 - 2 * t))) 0 = -(1 / 3) := by
  rw [(jacobiProperTime_deriv_deriv continuous_const one_pos tent_admissible).2,
    tent_indexForm_flat]

/-- Unit tidal curvature: the segment `[0, 5]` reaches past the conjugate point `π` of
`y'' + y = 0`, so it does not locally maximize proper time. -/
example : ¬ JacobiProperTimeLocalMax (fun _ => 1) 0 5 := by
  intro hMax
  obtain ⟨η, η', hAdm, hNeg⟩ := jacobi_indexForm_neg_beyond_conjugate (k := fun _ => 1) (c := 5)
    continuous_const Real.pi_pos (by linarith [Real.pi_le_four]) (y := Real.sin) (v := Real.cos)
    (fun t _ => ⟨(Real.hasDerivAt_sin t).hasDerivWithinAt,
      by simpa using (Real.hasDerivAt_cos t).hasDerivWithinAt⟩)
    Real.sin_zero Real.sin_pi
    ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by rw [Real.sin_pi_div_two]; norm_num⟩
  exact absurd (jacobiIndexFormNonneg_of_properTimeLocalMax continuous_const (by norm_num) hMax
    η η' hAdm) (not_le.2 hNeg)

/-- All hypotheses of the incompleteness theorem hold together: the `true` geodesic is complete
with unit tidal curvature, the `false` geodesic is incomplete, flat and maximizing. -/
example : ∃ g : Bool, (g = false) ∧ ¬ (g = true) :=
  hawking_penrose_incomplete_of_compact_time_level_maximal (M := ℝ) (G := Bool)
    (chronological := (· < ·)) (time := id) continuous_id id continuous_id (fun _ => rfl)
    (fun _ _ h => h) (by simp)
    (fun g => g = true) (fun g => g = false) (fun g _ => if g then 1 else 0)
    (fun _ => ⟨false, rfl⟩)
    (fun g hg => by subst hg; exact continuous_const)
    (fun g hg t => by subst hg; norm_num)
    (fun g hg => by subst hg; exact ⟨0, by norm_num⟩)
    (fun g hComplete hMax => by subst hComplete; exact absurd hMax (by decide))

end Coelestis.GeneralRelativity.Test
