import CoelestisStatements.SolidState.IntegralArithmeticConjugacyAssembly

/-!
# Exact full actions from conventional cell symmetries (SS-11)

A prescribed normalized matrix group lifts into the actual lattice
isometries when every action preserves the exact coordinate grid and the
physical metric pulled back by the frame. If its cardinality equals the
actual holohedry order, the inclusion is equality. The conclusion aligns
the full group in the same coordinates that describe the lattice.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-- An entire conventional matrix action agrees with the actual physical holohedry
when its maps preserve the lattice grid and pulled-back metric and it has the actual order. -/
theorem conventional_grid_actions_of_holohedry_order (L : Submodule ℤ E3)
    [Finite (LatticeIsometry L)] (F : V3 ≃ₗ[ℝ] E3) (S : Set V3) (G : Set M3)
    (hGrid : F '' S = (L : Set E3))
    (hMaps : ∀ A ∈ G, (fun x : V3 => A *ᵥ x) '' S = S)
    (hMetric : ∀ A ∈ G, ∀ x y : V3, ⟪F (A *ᵥ x), F (A *ᵥ y)⟫ = ⟪F x, F y⟫)
    (hOrder : G.ncard = Nat.card (LatticeIsometry L)) :
    conjugatedLatticeAction F '' matrixLatticeActions G = actualLatticeActions L := by
  sorry

/-- An independent sign choice preserves every coset of the normalized half-grid. -/
theorem normalized_half_grid_sign_image (S : Set (Fin 3 → Fin 2)) (s : Fin 3 → Bool) :
    orthoSign s '' orthoNormalizedGrid S = orthoNormalizedGrid S := by
  sorry

/-- Permuting axes maps the normalized half-grid to the half-grid of the
correspondingly permuted offsets. -/
theorem normalized_half_grid_permutation_image (S : Set (Fin 3 → Fin 2))
    (σ : Equiv.Perm (Fin 3)) :
    (fun x : V3 => x ∘ σ.symm) '' orthoNormalizedGrid S =
      orthoNormalizedGrid ((fun u : Fin 3 → Fin 2 => u ∘ σ.symm) '' S) := by
  sorry

end Coelestis.SolidState
