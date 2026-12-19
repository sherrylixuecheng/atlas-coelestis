import Coelestis.SolidState.HexagonalTrigonalCentering

/-! SS-11 · Representative centering and primitive axial translations. -/
set_option autoImplicit false
namespace Coelestis.SolidState

example : (2,1,1) ∈ hexCentered 1 := by
  norm_num [hexCentered]

example : (2,1,1) ∉ hexPrimitive := by
  norm_num [hexPrimitive]

example : (0,0,3) ∈ hexCentered 1 := by
  norm_num [hexCentered]

private def testedCenteredCell : AddSubgroup HexTriple where
  carrier := hexCentered 1
  zero_mem' := by
    change (3 : ℤ) ∣ 0 + 1 * 0 ∧ (3 : ℤ) ∣ 0 - 1 * 0
    norm_num
  add_mem' := by
    rintro ⟨x,y,z⟩ ⟨a,b,c⟩ hp hq
    change (3 ∣ x + 1 * z) ∧ 3 ∣ y - 1 * z at hp
    change (3 ∣ a + 1 * c) ∧ 3 ∣ b - 1 * c at hq
    change (3 ∣ (x + a) + 1 * (z + c)) ∧ 3 ∣ (y + b) - 1 * (z + c)
    exact ⟨by omega, by omega⟩
  neg_mem' := by
    rintro ⟨x,y,z⟩ hp
    change (3 ∣ x + 1 * z) ∧ 3 ∣ y - 1 * z at hp
    change (3 ∣ -x + 1 * (-z)) ∧ 3 ∣ -y - 1 * (-z)
    exact ⟨by omega, by omega⟩

example : ((testedCenteredCell : Set HexTriple) = hexPrimitive ∨
    (testedCenteredCell : Set HexTriple) = hexCentered 1 ∨
    (testedCenteredCell : Set HexTriple) = hexCentered (-1)) := by
  apply hex_threefold_centering
  · intro x y
    change (3 ∣ x + 1 * 0) ∧ (3 ∣ y - 1 * 0) ↔ (3 ∣ x) ∧ (3 ∣ y)
    simp
  · intro z
    change (3 ∣ (0 : ℤ) + 1 * z) ∧ (3 ∣ 0 - 1 * z) ↔ (3 ∣ z)
    constructor
    · intro h
      omega
    · intro h
      exact ⟨by omega, by omega⟩
  · intro x y z hp
    change (3 ∣ x + 1 * z) ∧ 3 ∣ y - 1 * z at hp
    change (3 ∣ -y + 1 * z) ∧ 3 ∣ (x - y) - 1 * z
    exact ⟨by omega, by omega⟩

end Coelestis.SolidState
