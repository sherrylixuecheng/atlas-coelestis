import CoelestisStatements.QuantumFieldTheory.WeinbergWittenSpinPacketsParent
import CoelestisStatements.QuantumFieldTheory.MassiveLittleGroup

/-!
# QF-22 · The concrete nonzero future massless orbit

The Physlib spin projection preserves the future branch of the null
cone. In spatial coordinates the time component is the Euclidean
momentum norm. Pulling the action back through this chart gives an
actual action on the nonzero spatial momenta. Restricted Lorentz
orbit classification and surjectivity of the spin projection make
this action transitive and supply a section.
-/

set_option autoImplicit false

open Complex Matrix MatrixGroups Set
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)
local notation "Spin" => SL(2, ℂ)
local notation "V3" => EuclideanSpace ℝ (Fin 3)
local notation "X" => {k : V3 // k ≠ 0}

/-- Spatial chart of the transformed future massless momentum.
At the coordinate origin the formula returns zero. -/
noncomputable def weinbergWittenMasslessSpatialAction (g : Spin) (k : V3) : V3 :=
  weinbergWittenSpatialChart (weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k)

/-- The spin projection sends a nonzero future massless momentum
to a positive-energy momentum represented by the same shell chart. -/
theorem weinberg_witten_spin_preserves_future_massless_shell
    (g : SL(2, ℂ)) (k : EuclideanSpace ℝ (Fin 3)) (hk : k ≠ 0) :
    0 < ((weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k) 0).re ∧
      weinbergWittenMasslessSpatialAction g k ≠ 0 ∧
      weinbergWittenMasslessShell (weinbergWittenMasslessSpatialAction g k) =
        weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell k := by
  sorry

/-- The spin action on the nonzero massless spatial chart is
equivariant with the four-momentum shell and has a single orbit. -/
theorem weinberg_witten_massless_spin_orbit :
    ∃ action : MulAction Spin X,
    letI := action
    (∀ (g : Spin) (x : X), (g • x).val = weinbergWittenMasslessSpatialAction g x.val) ∧
    (∀ (g : Spin) (x : X),
      weinbergWittenMasslessShell (g • x).val =
        weinbergWittenSpinLorentz g *ᵥ weinbergWittenMasslessShell x.val) ∧
    ∀ x y : X, ∃ g : Spin, g • x = y := by
  sorry

end Coelestis.QuantumFieldTheory
