import Coelestis.Astrophysics.BondiTransonicProfiles

/-!
# AC-16 · Tests for the normalized transonic Bondi profiles

* Non-vacuity: the isothermal profile exists, passes through the sonic point `M 1 = 1`
  with slope `-1`; for `γ = 4/3` (inside `1 < γ < 5/3`) the polytropic profile exists
  with sonic slope `-√(1/2)`.
* Known answer: for every `γ` the sonic point `x = 1`, `m = 1` satisfies the selected
  polytropic relation, since both normalized Bernoulli factors equal one there.
-/

set_option autoImplicit false

namespace Coelestis.Astrophysics

example : ∃ M : ℝ → ℝ, M 1 = 1 ∧ HasDerivAt M (-1) 1 := by
  obtain ⟨M, hM, hSlope⟩ := bondi_isothermal_transonic_profile
  exact ⟨M, (hM 1 zero_lt_one).2.2.2.2 rfl, hSlope⟩

example : ∃ M : ℝ → ℝ, M 1 = 1 ∧ HasDerivAt M (-Real.sqrt (1 / 2)) 1 := by
  obtain ⟨M, hM, hSlope⟩ := bondi_polytropic_transonic_profile (4 / 3) (by norm_num) (by norm_num)
  refine ⟨M, (hM 1 zero_lt_one).2.2.2.2 rfl, ?_⟩
  convert hSlope using 1 <;> norm_num

/-- Known answer: the sonic point lies on the selected polytropic relation for every `γ`. -/
example (γ : ℝ) : IsBondiPolytropicProfileAt γ 1 1 := by
  unfold IsBondiPolytropicProfileAt
  intro twoPowers b
  refine ⟨one_pos, ?_, id, id, fun _ => rfl⟩
  simp only [twoPowers, Real.one_rpow, mul_one]
  have hLeft : 2 - b + b = 2 := by ring
  have hRight : 2 * b + (1 - 2 * b) = 1 := by ring
  rw [hLeft, hRight]
  ring

end Coelestis.Astrophysics
