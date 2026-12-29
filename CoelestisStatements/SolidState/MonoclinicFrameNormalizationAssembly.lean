import CoelestisStatements.SolidState.MonoclinicCentering

/-!
# Oblique-plane normalization for a monoclinic lattice (SS-11)

The axial reflection of a full real-spanning three-dimensional lattice gives
both doubled pure components of each lattice point. The pure basal subgroup
is discrete and spans the whole real plane. Mathlib's `IsZLattice.basis`
therefore supplies a two-generator integral basis without a reduction
argument. Along the axis the pure subgroup is cyclic. In these coordinates,
the existing monoclinic half-grid theorem exhausts the primitive and the
three equivalent orientations of the base-centred cell.

Catalogue bibliography: `bravais1850systemes` and `hahn2006international`.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

local notation "V2" => (Fin 2 → ℝ)

/-- Place a conventional coordinate triple in a frame with an oblique basal pair and an
axial period `c` perpendicular to its plane. -/
noncomputable def monoclinicFramePoint (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let v := p.1 • e 0 + p.2.1 • e 1
  (v 0, v 1, c * p.2.2)

/-- Axial reflection in a full lattice forces the pure oblique plane to have an integral
basis of two vectors. The same two vectors form a basis of the real plane. -/
theorem monoclinic_pure_basal_basis (N : Submodule ℤ (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    [IsZLattice ℝ N] (hReflect : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, y, -z) ∈ N) :
    ∃ e : Module.Basis (Fin 2) ℝ V2, ∀ x y : ℝ,
      monoclinicFramePoint e 1 (x, y, 0) ∈ N ↔ ∃ i j : ℤ, x = i ∧ y = j := by
  sorry

/-- A full discrete lattice closed under axial reflection admits a conventional oblique-plane
cell, with primitive or one of the three equivalent base-centred half-offset orientations. -/
theorem monoclinic_reflection_conventional_cell (N : Submodule ℤ (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    [IsZLattice ℝ N] (hReflect : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, y, -z) ∈ N) :
    ∃ (e : Module.Basis (Fin 2) ℝ V2) (c : ℝ) (S : Set OrthoParity), 0 < c ∧
      (S = orthoP ∨ S = {0, (1, 0, 1)} ∨ S = {0, (0, 1, 1)} ∨ S = {0, (1, 1, 1)}) ∧
      ∀ x y z : ℝ, monoclinicFramePoint e c (x, y, z) ∈ N ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = i + orthoHalf u.1 ∧ y = j + orthoHalf u.2.1 ∧ z = k + orthoHalf u.2.2 := by
  sorry

end Coelestis.SolidState
