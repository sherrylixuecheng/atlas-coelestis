import Coelestis.SolidState.SpaceGroupExtensionDefect

/-! Tests for `SpaceGroupExtensionDefect` (SS-03).

Non-trivial point group: `ℤˣ = {±1}` acting on the line `V = ℚ` by reflection `x ↦ -x`, with
translation lattice `L = ℤ ⊂ ℚ`. The affine representatives carry shifts `u(1) = 1` and
`u(-1) = 1/2`; the shift `1/2` is not a lattice vector, but every defect is.
Known answers: `defect(-1, -1) = 1/2 - 1/2 - 1 = -1`, `defect(1, 1) = 1`, and `|ℤˣ| = 2`.
Witness: the lattice-valued defect satisfies the cocycle identity and is annihilated by the
group order `2` up to a lattice coboundary. -/

set_option autoImplicit false

open Coelestis.SolidState

example : spaceGroupDefect (fun _ : PUnit => (3 : ℤ)) 1 1 = 3 := by
  norm_num [spaceGroupDefect]

/-- Shifts of the affine representatives of `±1`. -/
private noncomputable def sgU : ℤˣ → ℚ := fun g => if g = 1 then 1 else 1 / 2

/-- The translation lattice `ℤ ⊂ ℚ`. -/
private def sgL : AddSubgroup ℚ := (Int.castAddHom ℚ).range

/-- Known answer: the defect of the reflection with itself is `-1`. -/
private lemma defect_mm : spaceGroupDefect sgU (-1) (-1) = -1 := by
  simp [spaceGroupDefect, sgU, Units.smul_def]

/-- Known answer: the defect of the identity with itself is `1`. -/
private lemma defect_11 : spaceGroupDefect sgU 1 1 = 1 := by
  simp [spaceGroupDefect, sgU]

private lemma defect_1m : spaceGroupDefect sgU 1 (-1) = 1 := by
  simp [spaceGroupDefect, sgU]

private lemma defect_m1 : spaceGroupDefect sgU (-1) 1 = -1 := by
  simp [spaceGroupDefect, sgU, Units.smul_def]

private lemma sg_lattice : ∀ g h, spaceGroupDefect sgU g h ∈ sgL := by
  intro g h
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl
  · rw [defect_11]; exact ⟨1, by simp⟩
  · rw [defect_1m]; exact ⟨1, by simp⟩
  · rw [defect_m1]; exact ⟨-1, by simp⟩
  · rw [defect_mm]; exact ⟨-1, by simp⟩

/-- Known answer: the point group has order `2`. -/
example : Fintype.card ℤˣ = 2 := by decide

/-- Witness of the cocycle identity at the reflection. -/
example : spaceGroupDefect sgU (-1) (-1) + spaceGroupDefect sgU ((-1) * (-1)) (-1) =
    (-1 : ℤˣ) • spaceGroupDefect sgU (-1) (-1) + spaceGroupDefect sgU (-1) ((-1) * (-1)) :=
  space_group_defect_cocycle sgU (-1) (-1) (-1)

/-- Witness: the lattice-valued defect is annihilated by the group order. -/
example : ∃ b : ℤˣ → sgL, ∀ g h,
    Fintype.card ℤˣ • spaceGroupDefect sgU g h = (b g : ℚ) + g • (b h : ℚ) - (b (g * h) : ℚ) :=
  space_group_defect_annihilated sgU sgL sg_lattice
