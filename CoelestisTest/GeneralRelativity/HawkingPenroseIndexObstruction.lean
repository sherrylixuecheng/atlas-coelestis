import Coelestis.GeneralRelativity.HawkingPenroseIndexObstruction

/-!
# GR-45 · Scalar index-form obstruction checks

Known answer: for unit tidal curvature the field `sin` vanishes at `0` and `π`, so on `[0, 5]`
some fixed-endpoint variation has negative index form. Flat curvature has nonnegative index
form on every segment, so the second-variation condition is satisfiable and the obstruction
depends on curvature. A witness on `ℝ` shows that all hypotheses of the incompleteness
theorem hold together.
-/

namespace Coelestis.GeneralRelativity.Test

open Set Coelestis.GeneralRelativity

/-- Known answer: past the conjugate point `π` of `y'' + y = 0`, the index form on `[0, 5]`
takes a negative value. -/
theorem jacobiIndexForm_unit_neg_on_five :
    ∃ η η' : ℝ → ℝ, JacobiAdmissibleVariation 0 5 η η' ∧
      jacobiIndexForm (fun _ => 1) 0 5 η η' < 0 :=
  jacobi_indexForm_neg_beyond_conjugate continuous_const Real.pi_pos
    (by linarith [Real.pi_le_four]) (y := Real.sin) (v := Real.cos)
    (fun t _ => ⟨(Real.hasDerivAt_sin t).hasDerivWithinAt,
      by simpa using (Real.hasDerivAt_cos t).hasDerivWithinAt⟩)
    Real.sin_zero Real.sin_pi
    ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by rw [Real.sin_pi_div_two]; norm_num⟩

/-- Unit curvature therefore fails the second-variation condition on `[0, 5]`. -/
example : ¬ JacobiIndexFormNonneg (fun _ => 1) 0 5 := by
  intro hNonneg
  obtain ⟨η, η', hAdm, hNeg⟩ := jacobiIndexForm_unit_neg_on_five
  exact absurd (hNonneg η η' hAdm) (not_le.2 hNeg)

/-- Flat curvature: the index form is `∫ η'²`, nonnegative on every segment. -/
theorem jacobiIndexFormNonneg_flat {a c : ℝ} (hac : a ≤ c) :
    JacobiIndexFormNonneg (fun _ => 0) a c := by
  intro η η' _
  unfold jacobiIndexForm
  exact intervalIntegral.integral_nonneg hac fun t _ => by simp only [zero_mul, sub_zero]; positivity

/-- A nonzero admissible variation: the tent `t (1 - t)` on `[0, 1]`. -/
example : JacobiAdmissibleVariation 0 1 (fun t => t * (1 - t)) (fun t => 1 - 2 * t) := by
  refine ⟨(by fun_prop : Continuous fun t : ℝ => t * (1 - t)).continuousOn, by norm_num,
    by norm_num, ⟨∅, fun t _ _ => ⟨?_, by fun_prop⟩⟩, ⟨1, fun t ht => ?_⟩⟩
  · have := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).const_sub 1)
    convert this using 1
    ring
  · exact abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- All hypotheses of the incompleteness theorem hold together: the `true` geodesic is complete
with unit tidal curvature, the `false` geodesic is incomplete, flat and maximizing. -/
example : ∃ g : Bool, (g = false) ∧ ¬ (g = true) :=
  hawking_penrose_incomplete_of_compact_time_level_index (M := ℝ) (G := Bool)
    (chronological := (· < ·)) (time := id) continuous_id id continuous_id (fun _ => rfl)
    (fun _ _ h => h) (by simp)
    (fun g => g = true) (fun g => g = false) (fun g _ => if g then 1 else 0)
    (fun _ => ⟨false, rfl⟩)
    (fun g hg => by subst hg; exact continuous_const)
    (fun g hg t => by subst hg; norm_num)
    (fun g hg => by subst hg; exact ⟨0, by norm_num⟩)
    (fun g hComplete hMax => by subst hComplete; exact absurd hMax (by decide))

end Coelestis.GeneralRelativity.Test
