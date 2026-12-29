import CoelestisStatements.SolidState.CubicSameTypeArithmeticAssembly
import CoelestisStatements.SolidState.CubicArithmeticCenteringAssembly
import CoelestisStatements.SolidState.ConventionalFrameHolohedryAssembly

/-!
# Actual cubic arithmetic classification (SS-11)

Signed coordinate permutations preserve the exact doubled P, I and F grids
and the metric in any conformal cubic frame. Their forty-eight lifts
exhaust the actual cubic holohedry and align the standard matrix table in
the same coordinates as the lattice. The arithmetic normalizer then
distinguishes P, I and F for actual lattices. Equal centring already
supplies a real similarity and hence arithmetic equivalence.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Parity" => (Fin 3 → Fin 2)

/-- In a suitable conformal conventional frame of an actual cubic lattice, both the
exact centring grid and the full standard cubic matrix action are aligned. -/
theorem actual_cubic_conventional_arithmetic_frame (L : Submodule ℤ E3) (S : Set OrthoParity)
    (hCard : Nat.card (LatticeIsometry L) = 48)
    (hCenter : CubicConventionalCentering L S) :
    ∃ F : V3 ≃ₗ[ℝ] E3, F '' (cubicIndexedPoint '' cubicDoubledGrid S) = (L : Set E3) ∧
      conjugatedLatticeAction F '' matrixLatticeActions (cpgRealSet 31) = actualLatticeActions L := by
  sorry

/-- Actual cubic lattices with specified conventional centre sets are arithmetically
equivalent exactly when their P, I or F centring agrees. -/
theorem actual_cubic_arithmetic_iff_centering (L K : Submodule ℤ E3) (S T : Set OrthoParity)
    (hL : Nat.card (LatticeIsometry L) = 48) (hK : Nat.card (LatticeIsometry K) = 48)
    (hS : CubicConventionalCentering L S) (hT : CubicConventionalCentering K T) :
    ActualLatticeArithmeticEquiv L K ↔ S = T := by
  sorry

end Coelestis.SolidState
