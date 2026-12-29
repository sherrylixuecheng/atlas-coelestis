import CoelestisStatements.SolidState.OrthorhombicArithmeticCenteringAssembly
import CoelestisStatements.SolidState.CrystallographicPointGroups

/-!
# Axial arithmetic distinction of primitive and centred cells (SS-11)

The complete monoclinic group singles out the axial reflection by its trace.
The complete tetragonal group singles out the axial half-turn as the common
square of its order-four elements. Hence any real linear lattice map
intertwining the entire groups preserves the pure axial projection, even
when the two conventional cells have different basal metrics.

Every pure axial component of a primitive-grid point belongs to that grid.
For a base-centred monoclinic or body-centred tetragonal grid, the nonzero
offset projects to an axial half-period outside the grid. This distinguishes
the primitive and centred arithmetic types in normalized conventional
coordinates independently of the basal coordinate presentation.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "V3" => (Fin 3 → ℝ)
local notation "Parity" => (Fin 3 → Fin 2)

/-- Pure axial projection in normalized monoclinic or tetragonal coordinates. -/
def axialGridProjection (x : V3) : V3 :=
  Pi.single 2 (x 2)

/-- The primitive offset set, or one mixed half-period with nonzero axial and basal
components. This includes all monoclinic C presentations and tetragonal I. -/
def AxialCenteringOffsets (S : Set Parity) : Prop :=
  S = {0} ∨ ∃ u : Parity, S = {0, u} ∧ u 2 = 1 ∧ u ≠ (Pi.single 2 (1 : Fin 2) : Parity)

/-- A conjugacy of the full monoclinic or tetragonal point groups intertwines their
distinguished pure axial projections. -/
theorem axial_grid_projection_conj (k : Fin 32) (hk : k = 4 ∨ k = 14)
    (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet k = cpgRealSet k)
    (x : V3) :
    axialGridProjection (A *ᵥ x) = A *ᵥ axialGridProjection x := by
  sorry

/-- Under arithmetic conjugacy of the full monoclinic or tetragonal point groups,
a normalized conventional cell is primitive precisely when its image is primitive.
This also covers the different oblique-plane presentations of base centring. -/
theorem axial_arithmetic_centering_primitive_iff (k : Fin 32) (hk : k = 4 ∨ k = 14)
    (S T : Set Parity) (hS : AxialCenteringOffsets S) (hT : AxialCenteringOffsets T)
    (A : M3) (hA : IsUnit A.det)
    (hConj : (fun R : M3 => A * R * A⁻¹) '' cpgRealSet k = cpgRealSet k)
    (hGrid : (fun x : V3 => A *ᵥ x) '' orthoNormalizedGrid S = orthoNormalizedGrid T) :
    S = {0} ↔ T = {0} := by
  sorry

end Coelestis.SolidState
