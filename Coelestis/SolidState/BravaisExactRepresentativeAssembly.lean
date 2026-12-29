import Coelestis.SolidState.TriclinicMonoclinicExampleRealizationAssembly
import Coelestis.SolidState.OrthorhombicConverseRealizationAssembly
import Coelestis.SolidState.HexagonalRhombohedralExampleRealizationAssembly
import Coelestis.SolidState.TetragonalCubicExampleRealizationAssembly

/-!
# Actual conventional representatives of the fourteen Bravais symbols (SS-11)

Each conventional symbol has a rank-three Euclidean lattice with the stated
grid or centring and the correct full holohedry order. The lattice is
specified as the integer span of an actual real basis. The other frame in
a centred example is its conventional coordinate frame. In particular, a
cell's point-set witness specifies the offset type independently of its
holohedry count.

These are existence witnesses for all fourteen symbols. Classification of
all lattices up to arithmetic conjugacy requires further equivalence results.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "Parity" => (Fin 3 → Fin 2)
local notation "Triple" => (ℝ × ℝ × ℝ)
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

/-- The fourteen standard conventional symbols of three-dimensional Bravais lattices. -/
inductive BravaisConventionalType
  | aP | mP | mC | oP | oI | oF | oC | hR | tP | tI | hP | cP | cI | cF
  deriving DecidableEq, Fintype

/-- The lattice system associated to a conventional Bravais symbol. -/
def BravaisConventionalType.system : BravaisConventionalType → LatticeSystem
  | .aP => .triclinic
  | .mP | .mC => .monoclinic
  | .oP | .oI | .oF | .oC => .orthorhombic
  | .hR => .rhombohedral
  | .tP | .tI => .tetragonal
  | .hP => .hexagonal
  | .cP | .cI | .cF => .cubic

/-- Point-set equality in an ordinary three-coordinate conventional frame. -/
def LatticeHasCoordinateGrid (b d : Basis3) (S : Set V3) : Prop :=
  ∀ x : V3, d.equivFun.symm x ∈ Submodule.span ℤ (Set.range b) ↔ x ∈ S

/-- Point-set equality in the doubled conventional frame of a body- or face-centred cubic grid.
The same I grid can be used with a tetragonal diagonal metric. -/
def LatticeHasDoubledGrid (b d : Basis3) (S : Set OrthoParity) : Prop :=
  ∀ p : Triple, d.equivFun.symm (cubicIndexedPoint p) ∈ Submodule.span ℤ (Set.range b) ↔
    p ∈ cubicDoubledGrid S

/-- Integer conventional coordinates. -/
def conventionalIntegerGrid : Set V3 :=
  {x | ∃ n : Fin 3 → ℤ, x = fun i => (n i : ℝ)}

/-- The exact conventional geometry of the chosen representatives. Orthorhombic
representatives use the fixed separated periods 1, 3, and 9. Tetragonal representatives
use squared axial ratio 3. These witness choices impose no condition on arbitrary lattices. -/
def BravaisRepresentativeGeometry (b : Basis3) : BravaisConventionalType → Prop
  | .aP => LatticeHasCoordinateGrid b b (orthoNormalizedGrid ({0} : Set Parity))
  | .mP => ∃ g : Fin 4 → ℝ, RealBasisHasGram b (monoclinicGram g) ∧
      LatticeHasCoordinateGrid b b (orthoNormalizedGrid ({0} : Set Parity))
  | .mC => ∃ (g : Fin 4 → ℝ) (d : Basis3), RealBasisHasGram d (monoclinicGram g) ∧
      LatticeHasCoordinateGrid b d (orthoNormalizedGrid ({0, ![1,0,1]} : Set Parity))
  | .oP => (Submodule.span ℤ (Set.range b) : Set E3) =
      orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters 0)
  | .oI => (Submodule.span ℤ (Set.range b) : Set E3) =
      orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters 1)
  | .oF => (Submodule.span ℤ (Set.range b) : Set E3) =
      orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters 2)
  | .oC => (Submodule.span ℤ (Set.range b) : Set E3) =
      orthoSeparatedPlacement '' orthoNormalizedGrid (orthoStandardCenters 3)
  | .hR => ConventionalCellRealization b .rhombohedral
  | .tP => RealBasisHasGram b (Matrix.diagonal (![1,1,3] : V3)) ∧
      LatticeHasCoordinateGrid b b conventionalIntegerGrid
  | .tI => ∃ d : Basis3, RealBasisHasGram d (Matrix.diagonal (![1,1,3] : V3)) ∧
      LatticeHasDoubledGrid b d orthoI
  | .hP => ConventionalCellRealization b .hexagonal
  | .cP => RealBasisHasGram b 1 ∧ LatticeHasCoordinateGrid b b conventionalIntegerGrid
  | .cI => ∃ d : Basis3, RealBasisHasGram d 1 ∧ LatticeHasDoubledGrid b d orthoI
  | .cF => ∃ d : Basis3, RealBasisHasGram d 1 ∧ LatticeHasDoubledGrid b d orthoF

private lemma standard_basis_primitive_grid (b : Basis3) :
    LatticeHasCoordinateGrid b b conventionalIntegerGrid := by
  intro x
  rw [b.mem_span_iff_repr_mem ℤ]
  simp only [← Module.Basis.equivFun_apply, b.equivFun.apply_symm_apply]
  change (∀ i, x i ∈ Set.range (algebraMap ℤ ℝ)) ↔ ∃ n : Fin 3 → ℤ, x = fun i => (n i : ℝ)
  constructor
  · intro h
    choose n hn using h
    exact ⟨n, funext fun i => (hn i).symm⟩
  · rintro ⟨n, rfl⟩ i
    exact ⟨n i, rfl⟩

private lemma cartesian_basis_unit_gram :
    RealBasisHasGram (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis 1 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  intro v w
  have he : b.equivFun = WithLp.linearEquiv 2 ℝ V3 := by
    rw [show b = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis from rfl,
      OrthonormalBasis.coe_toBasis_repr]
    apply LinearEquiv.ext
    intro x
    funext i
    rfl
  change ⟪b.equivFun.symm v, b.equivFun.symm w⟫ = w ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)
  rw [he]
  simp [PiLp.inner_apply, RCLike.inner_apply, dotProduct]

/-- The conventional symbol type has fourteen elements. -/
theorem bravais_conventional_type_card : Fintype.card BravaisConventionalType = 14 := by
  decide +kernel

/-- Every conventional Bravais symbol is realized by an actual Euclidean lattice
with its exact conventional centring and the corresponding full holohedry order. -/
theorem every_bravais_conventional_type_realized (t : BravaisConventionalType) :
    ∃ b : Basis3, BravaisRepresentativeGeometry b t ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = t.system.holohedryOrder := by
  cases t with
  | aP =>
      obtain ⟨_, b, _, _, hOrder, hGrid⟩ := triclinic_primitive_actual_example
      exact ⟨b, hGrid, hOrder⟩
  | mP =>
      obtain ⟨g, b, _, _, hGram, _, hOrder, _, hGrid, _⟩ := monoclinic_primitive_centered_actual_examples
      exact ⟨b, ⟨g, hGram, hGrid⟩, hOrder⟩
  | mC =>
      obtain ⟨g, d, b, _, hGram, _, _, hOrder, _, hGrid⟩ := monoclinic_primitive_centered_actual_examples
      exact ⟨b, ⟨g, d, hGram, hGrid⟩, hOrder⟩
  | oP =>
      obtain ⟨b, hGrid, hOrder, _⟩ := orthorhombic_standard_centerings_realized 0
      exact ⟨b, hGrid, hOrder⟩
  | oI =>
      obtain ⟨b, hGrid, hOrder, _⟩ := orthorhombic_standard_centerings_realized 1
      exact ⟨b, hGrid, hOrder⟩
  | oF =>
      obtain ⟨b, hGrid, hOrder, _⟩ := orthorhombic_standard_centerings_realized 2
      exact ⟨b, hGrid, hOrder⟩
  | oC =>
      obtain ⟨b, hGrid, hOrder, _⟩ := orthorhombic_standard_centerings_realized 3
      exact ⟨b, hGrid, hOrder⟩
  | hR =>
      obtain ⟨b, _, hOrder, hGrid⟩ := rhombohedral_centered_actual_example
      exact ⟨b, hGrid, hOrder⟩
  | tP =>
      obtain ⟨b, _, hGram, hOrder, _, hGrid, _⟩ := tetragonal_primitive_body_actual_examples
      exact ⟨b, ⟨hGram, hGrid⟩, hOrder⟩
  | tI =>
      obtain ⟨d, b, hGram, _, hOrder, _, hGrid⟩ := tetragonal_primitive_body_actual_examples
      exact ⟨b, ⟨d, hGram, hGrid⟩, hOrder⟩
  | hP =>
      obtain ⟨b, _, hOrder, hGrid⟩ := primitive_hexagonal_actual_example
      exact ⟨b, hGrid, hOrder⟩
  | cP =>
      let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      exact ⟨b, ⟨cartesian_basis_unit_gram, standard_basis_primitive_grid b⟩,
        standard_primitive_cubic_lattice_isometry_card⟩
  | cI =>
      obtain ⟨d, b, hGram, hOrder, hGrid⟩ := centered_cubic_actual_example false
      exact ⟨b, ⟨d, hGram, hGrid⟩, hOrder⟩
  | cF =>
      obtain ⟨d, b, hGram, hOrder, hGrid⟩ := centered_cubic_actual_example true
      exact ⟨b, ⟨d, hGram, hGrid⟩, hOrder⟩

end Coelestis.SolidState
