import Coelestis.Nuclear.NeutronActivation
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# NR-05 · Neutron activation tests

Known answers for `N σ φ = 1 · 2 · 3 = 6` and `λ = 1`: after one half-life of irradiation
(`t = ln 2`) the activity is half the saturation activity, `3`; a further decay for one half-life
halves it again to `3/2`. The witnesses show that the hypotheses of the uniqueness theorem and of
the decay-after-irradiation theorem can hold together (the explicit solutions satisfy them).
-/

namespace Coelestis.Nuclear.Test

open Coelestis.Nuclear

private theorem exp_neg_log_two : Real.exp (-1 * Real.log 2) = 1 / 2 := by
  rw [neg_one_mul, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

/-- Known answer: after one half-life of irradiation the activity is half of saturation. -/
private theorem activity_one_halfLife : activationActivity 1 2 3 1 (Real.log 2) = 3 := by
  rw [activationActivity_eq one_pos, exp_neg_log_two]; norm_num

/-- Known answer: the saturation activity is `N σ φ = 6`. -/
example : Filter.Tendsto (activationActivity 1 2 3 1) Filter.atTop (nhds 6) := by
  have := tendsto_activationActivity_saturation one_pos 1 2 3
  norm_num at this
  exact this

/-- Non-vacuity of the uniqueness theorem: `N*` itself satisfies all its hypotheses. -/
example : ContinuousOn (activatedNuclei 1 2 3 1) (Set.Ici 0) ∧
    (∀ t, 0 < t → HasDerivAt (activatedNuclei 1 2 3 1)
      (1 * 2 * 3 - 1 * activatedNuclei 1 2 3 1 t) t) ∧ activatedNuclei 1 2 3 1 0 = 0 :=
  ⟨fun t _ => (hasDerivAt_activatedNuclei one_pos 1 2 3 t).continuousAt.continuousWithinAt,
    fun t _ => hasDerivAt_activatedNuclei one_pos 1 2 3 t, activatedNuclei_zero 1 2 3 1⟩

/-- Free decay after irradiation for `ti = ln 2`, `λ = 1` (NP-01 decay law, Englib). -/
private noncomputable def afterIrradiation (td : ℝ) : ℝ :=
  activatedNuclei 1 2 3 1 (Real.log 2) * Real.exp (-1 * td)

private theorem hasDerivAt_afterIrradiation (td : ℝ) :
    HasDerivAt afterIrradiation (-1 * afterIrradiation td) td :=
  Englib.Nuclear.hasDerivAt_decay _ 1 td

/-- Non-vacuity of the decay-after-irradiation theorem. -/
example : ContinuousOn afterIrradiation (Set.Ici 0) ∧
    (∀ td, 0 < td → HasDerivAt afterIrradiation (-1 * afterIrradiation td) td) ∧
    afterIrradiation 0 = activatedNuclei 1 2 3 1 (Real.log 2) :=
  ⟨fun t _ => (hasDerivAt_afterIrradiation t).continuousAt.continuousWithinAt,
    fun t _ => hasDerivAt_afterIrradiation t, by simp [afterIrradiation]⟩

/-- Known answer: one half-life of irradiation then one half-life of decay gives `3/2`. -/
private theorem activity_after_decay :
    1 * afterIrradiation (Real.log 2) = 3 / 2 := by
  rw [decayedActivity_eq (N := 1) (σ := 2) (φ := 3) (ti := Real.log 2) one_pos
    (fun t _ => (hasDerivAt_afterIrradiation t).continuousAt.continuousWithinAt)
    (fun t _ => hasDerivAt_afterIrradiation t) (by simp [afterIrradiation])
    (Real.log_nonneg (by norm_num)), exp_neg_log_two]
  norm_num

end Coelestis.Nuclear.Test
