import Coelestis.SolidState.SpaceGroupShiftDenominator

/-! # SS-33 · A nonintegral coordinate reduces modulo the translation lattice -/

set_option autoImplicit false

namespace CoelestisTest.SolidState

open Coelestis.SolidState

example : ∃ j : Fin 3, ∃ z : ℤ, (-(4 : ℚ) / 3) = (j.val : ℚ) / 3 + z := by
  exact space_group_shift_residue 3 (by decide) (-(4 : ℚ) / 3) (-4) (by norm_num)

example : (-(4 : ℚ) / 3) = ((2 : Fin 3).val : ℚ) / 3 + ((-2 : ℤ) : ℚ) := by
  norm_num

/-! Inversion group of order two acting on ℚ by `±1`, with lattice `ℤ`. The identity carries the
lattice shift `1` and the inversion the half shift `1/2`, so the composition defects are the
nonzero lattice vectors `1, 1, −1, −1`. -/

/-- The group of order two, written multiplicatively. -/
private abbrev Z2 := Multiplicative (ZMod 2)

/-- The nontrivial element. -/
private abbrev σ : Z2 := Multiplicative.ofAdd 1

private theorem z2_cases (g : Z2) : g = 1 ∨ g = σ := by
  revert g; decide

private theorem σ_ne_one : σ ≠ 1 := by decide

private theorem σ_mul_σ : σ * σ = 1 := by decide

/-- Inversion `x ↦ −x` for the nontrivial element. -/
private noncomputable def signAction (g : Z2) : ℚ →ₗ[ℚ] ℚ :=
  if g = 1 then LinearMap.id else -LinearMap.id

private theorem signAction_one (x : ℚ) : signAction 1 x = x := by simp [signAction]

private theorem signAction_σ (x : ℚ) : signAction σ x = -x := by
  simp [signAction, σ_ne_one]

/-- Chosen shifts: `u 1 = 1`, `u σ = 1/2`. -/
private noncomputable def halfShift (g : Z2) : ℚ := if g = 1 then 1 else 1 / 2

private theorem halfShift_defect (g h : Z2) :
    halfShift g + signAction g (halfShift h) - halfShift (g * h) ∈
      AddSubgroup.zmultiples (1 : ℚ) := by
  rw [AddSubgroup.mem_zmultiples_iff]
  rcases z2_cases g with rfl | rfl <;> rcases z2_cases h with rfl | rfl
  · exact ⟨1, by simp [halfShift, signAction_one]⟩
  · exact ⟨1, by simp [halfShift, signAction_one, σ_ne_one]⟩
  · exact ⟨-1, by simp [halfShift, signAction_σ, σ_ne_one]⟩
  · exact ⟨-1, by simp [halfShift, signAction_σ, σ_ne_one, σ_mul_σ]⟩

/-- The theorem applies with a nontrivial group, action and defects. -/
example : ∃ p : ℚ, ∀ g : Z2, (Fintype.card Z2 : ℚ) • (halfShift g + signAction g p - p) ∈
    AddSubgroup.zmultiples (1 : ℚ) :=
  space_group_shift_denominator signAction halfShift _ halfShift_defect

/-- Known answer: the averaging origin `p = (1 + 1/2)/2 = 3/4` turns the inversion shift into
`1/2 − 2 · 3/4 = −1`, so `|G| = 2` times it is the lattice vector `−2`. -/
example : (Fintype.card Z2 : ℚ) • (halfShift σ + signAction σ (3 / 4) - 3 / 4) = -2 := by
  simp [halfShift, signAction_σ, σ_ne_one]
  norm_num

end CoelestisTest.SolidState
