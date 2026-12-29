import CoelestisStatements.QuantumFieldTheory.WignerContinuousSpinCircleParent

/-!
# QF-02 · A null little-group representation with nontrivial translations

The physical lower-triangular spin stabilizer acts through its planar
motion coordinates. Its unit diagonal entry gives a squared rotation,
and its unipotent subgroup gives the translations of the positive-radius
circle model.

Catalogue id: QF-02. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix MatrixGroups MeasureTheory

namespace Coelestis.QuantumFieldTheory

local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {p : V3 // p ≠ 0}
local notation "Spin" => SL(2, ℂ)

/-- The physical null little group at the unit axial momentum admits a
strongly continuous unitary representation in which a unipotent
translation acts nontrivially. -/
theorem wigner_null_little_group_nontrivial_translation_representation
    [MulAction Spin X] (o : X)
    (hBase : weinbergWittenMasslessShell o.val = weinbergWittenAxialMomentum 1)
    (hOrbit : ∀ (g : Spin) (p : X), weinbergWittenMasslessShell (g • p).val =
      weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell p.val)
    (r : ℝ) (hr : 0 < r) :
    ∃ ρ : MulAction.stabilizer Spin o →*
        (Lp ℂ 2 wignerCircleMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 wignerCircleMeasure),
      (∀ f, Continuous fun g : MulAction.stabilizer Spin o => ρ g f) ∧
      ∃ g : MulAction.stabilizer Spin o, g.val.val 1 1 = 1 ∧ ρ g ≠ 1 := by
  sorry

end Coelestis.QuantumFieldTheory
