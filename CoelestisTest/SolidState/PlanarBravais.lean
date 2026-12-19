import Coelestis.SolidState.PlanarBravais

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped InnerProductSpace

/-! Non-vacuity: the hypotheses of each case hold together for explicit Gram data. -/

-- square lattice ℤ²: a = c = 1, b = 0
example : holohedry 1 0 1 = ↑squareHolohedry :=
  holohedry_square one_pos rfl rfl

-- hexagonal lattice: |b₁| = |b₂| = 1 at 60°, so a = c = 1, b = 1/2 (scaled by 2 here)
example : holohedry 2 1 2 = ↑hexagonalHolohedry :=
  holohedry_hexagonal (by norm_num) (by norm_num) rfl

-- oblique lattice: 0 < 2b < a < c
example : holohedry 4 1 5 = ↑obliqueHolohedry :=
  holohedry_oblique (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- the reduced-case hypotheses of the classification are jointly satisfiable
example : IsPlanarBravaisHolohedry (holohedry 3 1 7) :=
  planar_bravais_classification (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! Known answers: the orders of the holohedries. -/

example : (holohedry 1 0 1).ncard = 8 :=
  holohedry_square_ncard one_pos rfl rfl

example : (holohedry 2 1 2).ncard = 12 :=
  holohedry_hexagonal_ncard (by norm_num) (by norm_num) rfl

example : (holohedry 4 1 5).ncard = 2 :=
  holohedry_oblique_ncard (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : (holohedry 1 0 3).ncard = 4 :=
  holohedry_rectangular_ncard one_pos rfl (by norm_num)

example : (holohedry 2 1 5).ncard = 4 :=
  holohedry_centredRectangular_ncard (by norm_num) (by norm_num) (by norm_num)

example : (holohedry 3 1 3).ncard = 4 :=
  holohedry_rhombic_ncard (by norm_num) (by norm_num) (by norm_num) rfl

/-! Known answers: explicit elements of the Gram equations. -/

-- rotation by 90° of the square lattice: b₁ ↦ b₂, b₂ ↦ -b₁
example : PreservesGram 1 0 1 0 (-1) 1 0 := by
  norm_num [PreservesGram]

-- rotation by 60° of the hexagonal lattice: b₁ ↦ b₂, b₂ ↦ b₂ - b₁
example : PreservesGram 2 1 2 0 (-1) 1 1 := by
  norm_num [PreservesGram]

-- the rotation by 90° is not a symmetry of a rectangular lattice with a < c
example : ¬ PreservesGram 1 0 3 0 (-1) 1 0 := by
  norm_num [PreservesGram]

/-! The isometry link applied to the identity map. -/

example {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (b₁ b₂ : V) :
    PreservesGram ⟪b₁, b₁⟫_ℝ ⟪b₁, b₂⟫_ℝ ⟪b₂, b₂⟫_ℝ 1 0 0 1 :=
  preservesGram_of_inner_preserving (fun x => x) (fun _ _ => rfl) b₁ b₂ 1 0 0 1
    (by simp) (by simp)

end Coelestis.SolidState
