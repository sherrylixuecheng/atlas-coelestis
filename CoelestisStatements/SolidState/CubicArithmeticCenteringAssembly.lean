import CoelestisStatements.SolidState.CubicCenteringSimilarity
import CoelestisStatements.SolidState.CrystallographicPointGroups

/-!
# Arithmetic distinctness of cubic centring (SS-11)

A real linear change of frame conjugating the full cubic point group to
itself is a similarity. Its pulled-back Gram matrix is invariant under the
diagonal sign changes and coordinate permutations. Two sign changes
annihilate the off-diagonal entries, and two swaps equalize the diagonal
entries. Consequently a lattice map that intertwines the full groups cannot
identify primitive, body-centred or face-centred cubic grids, by their
shortest-shell invariant.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "V3" => (Fin 3 → ℝ)
local notation "Triple" => (ℝ × ℝ × ℝ)

/-- Apply a Cartesian change-of-frame matrix to a conventional coordinate triple. -/
def cubicMatrixPoint (A : M3) (x : Triple) : Triple :=
  let v := A *ᵥ ![x.1, x.2.1, x.2.2]
  (v 0, v 1, v 2)

/-- A real linear conjugacy of the full cubic holohedry preserves the Euclidean
metric up to a positive scalar. -/
theorem cubic_point_group_normalizer_similarity (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet 31 = cpgRealSet 31) :
    ∃ s > (0 : ℝ), Aᵀ * A = s • (1 : M3) := by
  sorry

/-- An arithmetic change of cubic coordinates carries the lattice and conjugates its
entire cubic point group. Such a change preserves the P, I, or F centring type. -/
theorem cubic_arithmetic_centering_eq (S T : Set OrthoParity)
    (hS : S = orthoP ∨ S = orthoI ∨ S = orthoF)
    (hT : T = orthoP ∨ T = orthoI ∨ T = orthoF)
    (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet 31 = cpgRealSet 31)
    (hGrid : cubicMatrixPoint A '' cubicDoubledGrid S = cubicDoubledGrid T) :
    S = T := by
  sorry

end Coelestis.SolidState
