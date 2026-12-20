import CoelestisStatements.SolidState.TetragonalCenteredCell
import CoelestisStatements.SolidState.RhombohedralHexagonalCell
import CoelestisStatements.SolidState.MonoclinicCentering
import CoelestisStatements.SolidState.SellingReduction
import CoelestisStatements.SolidState.OrthorhombicCentering
import CoelestisStatements.SolidState.PrimitiveOrthorhombicHolohedry

/-! SS-11 · Finite Bravais-cell assembly.

This bundles the three proved finite-coordinate results currently available for
the three-dimensional Bravais classification.  It does not assert exhaustion
of the fourteen types.
-/
set_option autoImplicit false
namespace Coelestis.SolidState

theorem bravais_partial_assembly :
    (∀ a c x y z : ℝ,
      a ^ 2 * (x ^ 2 + y ^ 2) + c ^ 2 * z ^ 2 =
        (a ^ 2 / 2) * ((x + y) ^ 2 + (x - y) ^ 2) + c ^ 2 * z ^ 2) ∧
    (∀ x y z : ℤ,
      (x, y, z) ∈ Set.range rhombohedralHexReindex ↔
        3 ∣ x + z ∧ 3 ∣ z - y) ∧
    (∀ S : Set OrthoParity,
      0 ∈ S → (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) →
      (∀ x ∈ S, x.2.2 = 0 → x = 0) → (0, 0, 1) ∉ S →
      S = orthoP ∨ S = {0, (1, 0, 1)} ∨ S = {0, (0, 1, 1)} ∨
        S = {0, (1, 1, 1)}) := by
  exact ⟨fun a c x y z => tetragonal_reindex_metric a c x y z,
    fun x y z => rhombohedral_hex_range x y z,
    fun S h0 hAdd hPlane hAxis => monoclinic_half_grid_centering S h0 hAdd hPlane hAxis⟩

end Coelestis.SolidState

namespace Coelestis.SolidState

/-- Scope-closed parent assembly of the available Selling, centering, and Gram results.
It does not assert exhaustion of the fourteen Bravais types or equivalence of the models. -/
theorem bravais_partial_assembly_selling_centering_gram :
    (∀ b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      ∃ w, Relation.ReflTransGen SellingStep (superbaseOfBasis b) w ∧
        IsSuperbase (Submodule.span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w) ∧
    (∀ S : Set OrthoParity, 0 ∈ S →
      (∀ u ∈ S, ∀ v ∈ S, u + v ∈ S) →
      (1,0,0) ∉ S → (0,1,0) ∉ S → (0,0,1) ∉ S →
      S = orthoP ∨ S = orthoC ∨ S = {0, (1,0,1)} ∨ S = {0, (0,1,1)} ∨
        S = orthoI ∨ S = orthoF) ∧
    (∀ w : Fin 3 → ℝ, 0 < w 0 → w 0 < w 1 → w 1 < w 2 →
      ∀ M : Matrix (Fin 3) (Fin 3) ℤ,
      (∀ i j, orthorhombicGram w (fun k => M k i) (fun k => M k j) =
        if i = j then w i else 0) ↔
      ((∀ i j, i ≠ j → M i j = 0) ∧ (∀ i, M i i = 1 ∨ M i i = -1))) := by
  exact ⟨fun b => selling_reduction b,
    fun S h0 hadd hx hy hz => orthorhombic_centering_cases S h0 hadd hx hy hz,
    fun w hw0 hw01 hw12 M => primitive_orthorhombic_gram_stabilizer w hw0 hw01 hw12 M⟩

end Coelestis.SolidState
