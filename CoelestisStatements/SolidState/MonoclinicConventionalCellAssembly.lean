import CoelestisStatements.SolidState.CubicHolohedryConventionalCell
import CoelestisStatements.SolidState.MonoclinicFrameNormalizationAssembly

/-!
# Monoclinic conventional cell from an actual order-four lattice holohedry (SS-11)

The order-four table representatives are filtered by the central inversion
of every lattice, leaving `2/m`. Pullback through its orthonormal frame
preserves the full lattice property. Its axial reflection then supplies
an oblique primitive basal pair and a positive axial period, with a
primitive cell or one of the three base-centred presentations. The planar
swap or shear identifying their conventional centring type is
`monoclinic_centering_reindex`.

Catalogue bibliography: `bravais1850systemes` and Hahn, *International
Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "V2" => (Fin 2 → ℝ)

/-- Place an oblique-plane conventional cell into a physical Cartesian frame. -/
noncomputable def monoclinicPlacedPoint (P : M3) (e : Module.Basis (Fin 2) ℝ V2)
    (c : ℝ) (p : ℝ × ℝ × ℝ) : E3 :=
  let q := monoclinicFramePoint e c p
  cubicFramePoint P q.1 q.2.1 q.2.2

/-- Half-grid centring offsets repeated by the integer conventional translations. -/
def monoclinicHalfGrid (S : Set OrthoParity) : Set (ℝ × ℝ × ℝ) :=
  {p | ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
    p.1 = i + orthoHalf u.1 ∧ p.2.1 = j + orthoHalf u.2.1 ∧ p.2.2 = k + orthoHalf u.2.2}

/-- An actual rank-three lattice with four isometries has a primitive or base-centred
monoclinic conventional cell. The three offsets describe coordinate presentations of
the same base-centred type. -/
theorem monoclinic_conventional_cell_of_order4 (b : Module.Basis (Fin 3) ℝ E3)
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4) :
    ∃ (P : M3) (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (S : Set OrthoParity),
      P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧ 0 < c ∧
      (S = orthoP ∨ S = {0, (1, 0, 1)} ∨ S = {0, (0, 1, 1)} ∨ S = {0, (1, 1, 1)}) ∧
      (Submodule.span ℤ (Set.range b) : Set E3) = monoclinicPlacedPoint P e c '' monoclinicHalfGrid S := by
  sorry

end Coelestis.SolidState
