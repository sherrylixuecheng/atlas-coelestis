import CoelestisStatements.SolidState.BravaisExactRepresentativeAssembly

/-!
# Conventional half-grid and doubled integer coordinates (SS-11)

An integer coordinate equals twice its integer quotient by two plus the
appropriate half-grid residue. Thus ordinary conventional half-grid
coordinates and doubled integer coordinates describe the same point sets,
with centring offsets carried by the three residues modulo two.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

local notation "V3" => (Fin 3 → ℝ)
local notation "Parity" => (Fin 3 → Fin 2)

/-- The cubic doubled-coordinate grid is twice its ordinary coordinate half-grid.
The statement applies to every offset set, including the P, I and F centring subgroups. -/
theorem cubic_doubled_grid_as_half_grid (S : Set OrthoParity) :
    cubicIndexedPoint '' cubicDoubledGrid S =
      (fun x : V3 => (2 : ℝ) • x) '' orthoNormalizedGrid (orthoIndexedResidue '' S) := by
  sorry

/-- The zero-offset conventional half-grid is the integer grid. -/
theorem primitive_conventional_half_grid_eq :
    orthoNormalizedGrid ({0} : Set Parity) = conventionalIntegerGrid := by
  sorry

end Coelestis.SolidState
