import Coelestis.ChemicalEngineering.Danckwerts

/-!
# Tests for CE-07 · Axial dispersion with Danckwerts boundary conditions

1. **The hypotheses can hold together** (the statements are not vacuous): `D = u = L = 1`, `k = 2`
   satisfy `0 < D`, `0 < u`, `0 < L`, `0 ≤ k`; for these `Pe = 1`, `Da = 2` and `q = √9 = 3`.
2. **Known answer, no reaction**: for `Da = 0` we have `q = 1`, and the outlet ratio is exactly `1`
   for every `Pe`; it agrees with the plug-flow value `e^{-0} = 1`.
3. **Known answer through uniqueness**: with `k = 0` the constant profile `c ≡ c_in` solves the
   equation and both Danckwerts conditions, so by `danckwerts_unique` the two-exponential profile is
   identically `c_in` on `[0, L]`; in particular the profile's outlet value is `c_in`.
-/

namespace Coelestis.ChemicalEngineering.DanckwertsTest

open Coelestis.ChemicalEngineering Set

/-- Test 1: the parameter hypotheses are satisfiable. -/
example : ∃ D u k L : ℝ, 0 < D ∧ 0 < u ∧ 0 < L ∧ 0 ≤ k :=
  ⟨1, 1, 2, 1, one_pos, one_pos, one_pos, by norm_num⟩

/-- Test 1b: for `D = u = L = 1`, `k = 2` the dimensionless groups are `Pe = 1`, `Da = 2`, `q = 3`. -/
example : peclet 1 1 1 = 1 ∧ damkohler 2 1 1 = 2 ∧ danckwertsQ 1 1 2 1 = 3 := by
  refine ⟨by norm_num [peclet], by norm_num [damkohler], ?_⟩
  unfold danckwertsQ dispersionQ peclet damkohler
  rw [show (1 : ℝ) + 4 * (2 * 1 / 1) / (1 * 1 / 1) = 3 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Test 2: without reaction, `q = 1`. -/
private theorem dispersionQ_zero (Pe : ℝ) : dispersionQ Pe 0 = 1 := by
  simp [dispersionQ]

/-- Test 2b: without reaction the outlet ratio is `1` (nothing is consumed). -/
private theorem danckwertsRatio_zero (Pe : ℝ) : danckwertsRatio Pe 0 = 1 := by
  unfold danckwertsRatio
  rw [dispersionQ_zero]
  have := Real.exp_pos (Pe / 2)
  field_simp
  ring

/-- Test 2c: this agrees with the plug-flow limit `e^{-Da}` at `Da = 0`. -/
example : Filter.Tendsto (fun Pe => danckwertsRatio Pe 0) Filter.atTop (nhds 1) := by
  simpa using danckwertsRatio_tendsto_plugFlow 0

/-- Test 3: with `k = 0` the profile equals the feed concentration on the whole reactor,
obtained from uniqueness applied to the constant solution. -/
private theorem danckwertsProfile_noReaction {D u L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L) :
    ∀ x ∈ Icc 0 L, danckwertsProfile D u 0 L cin x = cin := by
  intro x hx
  have h := danckwerts_unique (c := fun _ => cin) (cin := cin) hD hu hL le_rfl
    (differentiable_const _) (by simp) (fun y _ => by simp) (by simp) (by simp) x hx
  exact h.symm

/-- Test 3b: the outlet ratio of the no-reaction profile is `1`, consistent with Test 2b. -/
example {D u L cin : ℝ} (hD : 0 < D) (hu : 0 < u) (hL : 0 < L) (hcin : cin ≠ 0) :
    danckwertsProfile D u 0 L cin L / cin = 1 := by
  rw [danckwertsProfile_noReaction hD hu hL L ⟨hL.le, le_rfl⟩, div_self hcin]

end Coelestis.ChemicalEngineering.DanckwertsTest
