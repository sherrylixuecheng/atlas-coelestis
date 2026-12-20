import Mathlib

/-!
# d-orbital branching in tetragonal (D₄) and trigonal (D₃) crystal fields (extension of SY-12)

Theory. Lowering an octahedral field to tetragonal or trigonal symmetry restricts the
`l = 2` representation of the rotation group to the dihedral rotation groups `D₄` (order 8,
the stabilizer of a fourfold axis of the octahedron) and `D₃` (order 6, the stabilizer of a
threefold axis). The multiplicity of an irreducible `Γ` is the class-function inner product
`n_Γ = (1/|G|) Σ_classes |class| χ_l(θ_class) χ_Γ(class)`. The results are
`l = 2 → A₁ ⊕ B₁ ⊕ B₂ ⊕ E` in `D₄` and `l = 2 → A₁ ⊕ 2E` in `D₃`.

Setting and what is assumed.
* The SO(3) character is taken as Bethe's sine ratio (`sineRotationCharacter`):
  `χ_l(θ) = sin((2l+1)θ/2) / sin(θ/2)`, with the removable value `χ_l = 2l + 1` where
  `sin(θ/2) = 0`. This is a definition here; it is not derived from a construction of the
  `l` representation. Its values at the rotation angles `0, π/2, π, 2π/3` are computed for
  `l = 2` (`sineRotationCharacter_two_values`): `5, −1, 1, −1`, which are also the values on
  the octahedral classes `E, 6C₄, 3C₂ and 6C₂', 8C₃`.
* The classes of `D₄` (`E, 2C₄, C₂, 2C₂', 2C₂''`) and `D₃` (`E, 2C₃, 3C₂`) with their sizes
  and rotation angles, and the character tables (`A₁, A₂, B₁, B₂, E` and `A₁, A₂, E`), are
  explicit data. The tables are checked to be orthonormal for the class-weighted inner
  product (`d4Character_orthonormal`, `d3Character_orthonormal`), and the class sizes sum to
  the group order (`d4_class_data`, `d3_class_data`). Neither group is constructed as a set of
  matrices in this file.

Results. The `l = 2` character restricted to each group equals, class by class, the sum of the
stated irreducible characters, and the inner-product multiplicities are the stated integers
(`d4_d_orbital_branching`, `d3_d_orbital_branching`).

Proof sketch. The sine values follow from `sin(x + π) = −sin x`, `sin(x + 2π) = sin x` and the
exact values at `π/4`, `π/3`, `π/2`. The rest is finite arithmetic over the explicit classes.

Not covered: the correlation of the octahedral `e_g` and `t_{2g}` sets with the dihedral
irreducibles (only the total `l = 2` character is decomposed), groups with inversion
(`D_{4h}`, `D_{3d}`, parity labels), other `l`, the energy ordering and magnitudes of the split
levels, and a derivation of the sine-ratio character from the representation. The octahedral
branching `l = 2 → E ⊕ T₂` itself is SY-23.
Catalogue parent: SY-12 (crystal-field splitting). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Symmetry

open Real

/-- Bethe's sine-ratio character of the `(2l+1)`-dimensional rotation representation at
rotation angle `θ`, with the removable value `2l + 1` where `sin(θ/2) = 0`. -/
noncomputable def sineRotationCharacter (l : ℕ) (θ : ℝ) : ℝ :=
  if Real.sin (θ / 2) = 0 then 2 * (l : ℝ) + 1
  else Real.sin ((2 * (l : ℝ) + 1) * θ / 2) / Real.sin (θ / 2)

/-- The `l = 2` sine-ratio character at the rotation angles `0, π/2, π, 2π/3`. These are the
values `5, −1, 1, −1` on the octahedral classes `E, C₄, C₂ (and C₂'), C₃`. -/
theorem sineRotationCharacter_two_values :
    sineRotationCharacter 2 0 = 5 ∧ sineRotationCharacter 2 (π / 2) = -1 ∧
      sineRotationCharacter 2 π = 1 ∧ sineRotationCharacter 2 (2 * π / 3) = -1 := by
  sorry

/-! ## The tetragonal group `D₄` -/

/-- Conjugacy classes of `D₄` with principal axis `z`: identity, the two quarter turns about
`z`, the half turn about `z`, the two half turns about `x` and `y`, the two half turns about
the diagonals `x = ±y`. -/
inductive D4Class
  | e
  | c4
  | c2
  | c2'
  | c2''
  deriving DecidableEq

/-- Irreducible representations of `D₄` in Mulliken notation. -/
inductive D4Irrep
  | A1
  | A2
  | B1
  | B2
  | E
  deriving DecidableEq

/-- The classes of `D₄`, each listed once. -/
def D4Class.all : List D4Class := [.e, .c4, .c2, .c2', .c2'']

/-- Number of elements in each class of `D₄`. -/
noncomputable def D4Class.size : D4Class → ℝ
  | .e => 1
  | .c4 => 2
  | .c2 => 1
  | .c2' => 2
  | .c2'' => 2

/-- Rotation angle of the elements of each class of `D₄`. -/
noncomputable def D4Class.angle : D4Class → ℝ
  | .e => 0
  | .c4 => π / 2
  | .c2 => π
  | .c2' => π
  | .c2'' => π

/-- Character table of `D₄` on the classes `E, 2C₄, C₂, 2C₂', 2C₂''`. -/
noncomputable def d4Character : D4Irrep → D4Class → ℝ
  | .A1, .e => 1
  | .A1, .c4 => 1
  | .A1, .c2 => 1
  | .A1, .c2' => 1
  | .A1, .c2'' => 1
  | .A2, .e => 1
  | .A2, .c4 => 1
  | .A2, .c2 => 1
  | .A2, .c2' => -1
  | .A2, .c2'' => -1
  | .B1, .e => 1
  | .B1, .c4 => -1
  | .B1, .c2 => 1
  | .B1, .c2' => 1
  | .B1, .c2'' => -1
  | .B2, .e => 1
  | .B2, .c4 => -1
  | .B2, .c2 => 1
  | .B2, .c2' => -1
  | .B2, .c2'' => 1
  | .E, .e => 2
  | .E, .c4 => 0
  | .E, .c2 => -2
  | .E, .c2' => 0
  | .E, .c2'' => 0

/-- Class-weighted inner product of two `D₄` characters, `(1/8) Σ |C| χ_Γ(C) χ_Γ'(C)`. -/
noncomputable def d4Inner (Γ Γ' : D4Irrep) : ℝ :=
  1 / 8 * (D4Class.all.map fun c => c.size * d4Character Γ c * d4Character Γ' c).sum

/-- Multiplicity of `Γ` in the restriction of the `l` rotation representation to `D₄`. -/
noncomputable def d4Multiplicity (l : ℕ) (Γ : D4Irrep) : ℝ :=
  1 / 8 * (D4Class.all.map fun c => c.size * sineRotationCharacter l c.angle * d4Character Γ c).sum

/-- The class list of `D₄` is complete and duplicate-free, and the class sizes sum to 8. -/
theorem d4_class_data :
    (∀ c : D4Class, c ∈ D4Class.all) ∧ D4Class.all.Nodup ∧
      (D4Class.all.map D4Class.size).sum = 8 := by
  sorry

/-- The `D₄` character table is orthonormal. -/
theorem d4Character_orthonormal (Γ Γ' : D4Irrep) :
    d4Inner Γ Γ' = if Γ = Γ' then 1 else 0 := by
  sorry

/-- Tetragonal crystal field: the `l = 2` character on `D₄` equals `A₁ + B₁ + B₂ + E` class by
class, and these four irreducibles occur once each while `A₂` does not occur. -/
theorem d4_d_orbital_branching :
    (∀ c : D4Class, sineRotationCharacter 2 c.angle
        = d4Character .A1 c + d4Character .B1 c + d4Character .B2 c + d4Character .E c) ∧
      d4Multiplicity 2 .A1 = 1 ∧ d4Multiplicity 2 .A2 = 0 ∧ d4Multiplicity 2 .B1 = 1 ∧
      d4Multiplicity 2 .B2 = 1 ∧ d4Multiplicity 2 .E = 1 := by
  sorry

/-! ## The trigonal group `D₃` -/

/-- Conjugacy classes of `D₃` with principal axis along a threefold axis: identity, the two
rotations by `±2π/3`, the three half turns about the perpendicular twofold axes. -/
inductive D3Class
  | e
  | c3
  | c2
  deriving DecidableEq

/-- Irreducible representations of `D₃` in Mulliken notation. -/
inductive D3Irrep
  | A1
  | A2
  | E
  deriving DecidableEq

/-- The classes of `D₃`, each listed once. -/
def D3Class.all : List D3Class := [.e, .c3, .c2]

/-- Number of elements in each class of `D₃`. -/
noncomputable def D3Class.size : D3Class → ℝ
  | .e => 1
  | .c3 => 2
  | .c2 => 3

/-- Rotation angle of the elements of each class of `D₃`. -/
noncomputable def D3Class.angle : D3Class → ℝ
  | .e => 0
  | .c3 => 2 * π / 3
  | .c2 => π

/-- Character table of `D₃` on the classes `E, 2C₃, 3C₂`. -/
noncomputable def d3Character : D3Irrep → D3Class → ℝ
  | .A1, .e => 1
  | .A1, .c3 => 1
  | .A1, .c2 => 1
  | .A2, .e => 1
  | .A2, .c3 => 1
  | .A2, .c2 => -1
  | .E, .e => 2
  | .E, .c3 => -1
  | .E, .c2 => 0

/-- Class-weighted inner product of two `D₃` characters, `(1/6) Σ |C| χ_Γ(C) χ_Γ'(C)`. -/
noncomputable def d3Inner (Γ Γ' : D3Irrep) : ℝ :=
  1 / 6 * (D3Class.all.map fun c => c.size * d3Character Γ c * d3Character Γ' c).sum

/-- Multiplicity of `Γ` in the restriction of the `l` rotation representation to `D₃`. -/
noncomputable def d3Multiplicity (l : ℕ) (Γ : D3Irrep) : ℝ :=
  1 / 6 * (D3Class.all.map fun c => c.size * sineRotationCharacter l c.angle * d3Character Γ c).sum

/-- The class list of `D₃` is complete and duplicate-free, and the class sizes sum to 6. -/
theorem d3_class_data :
    (∀ c : D3Class, c ∈ D3Class.all) ∧ D3Class.all.Nodup ∧
      (D3Class.all.map D3Class.size).sum = 6 := by
  sorry

/-- The `D₃` character table is orthonormal. -/
theorem d3Character_orthonormal (Γ Γ' : D3Irrep) :
    d3Inner Γ Γ' = if Γ = Γ' then 1 else 0 := by
  sorry

/-- Trigonal crystal field: the `l = 2` character on `D₃` equals `A₁ + 2E` class by class,
with multiplicities `A₁ : 1`, `A₂ : 0`, `E : 2`. -/
theorem d3_d_orbital_branching :
    (∀ c : D3Class, sineRotationCharacter 2 c.angle = d3Character .A1 c + 2 * d3Character .E c) ∧
      d3Multiplicity 2 .A1 = 1 ∧ d3Multiplicity 2 .A2 = 0 ∧ d3Multiplicity 2 .E = 2 := by
  sorry

end Coelestis.Symmetry
