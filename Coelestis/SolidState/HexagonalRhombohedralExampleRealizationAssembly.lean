import Coelestis.SolidState.IntegralGramLatticeRealizationAssembly
import Coelestis.SolidState.BravaisConventionalExhaustionAssembly
import Coelestis.SolidState.PrimitiveRhombohedralHolohedry

/-!
# Actual primitive hexagonal and R-centred rhombohedral examples (SS-11)

The positive-definite primitive hexagonal and rhombohedral Gram matrices
realize actual rank-three lattices. Their verified integral stabilizer
tables transfer to 24 and 12 actual isometries. The corresponding
conventional-cell theorems supply the exact primitive hexagonal and
R-centred trigonal point sets of the examples.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)

private lemma hexagonal_unit_gram_posDef : (primitiveHexagonalGram 1 1).PosDef := by
  let B : M3 := !![1, -(1/2), 0; 0, 1, 0; 0, 0, 1]
  let D : M3 := Matrix.diagonal ![2, (3/2), 2]
  have hG : primitiveHexagonalGram 1 1 = Bᵀ * D * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [primitiveHexagonalGram, B, D, Matrix.diagonal_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  have hD : D.PosDef := Matrix.posDef_diagonal_iff.mpr (fun i => by
    fin_cases i <;> norm_num)
  have hB : Function.Injective (fun v : V3 => B *ᵥ v) := by
    intro v w h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    norm_num [B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h₀ h₁ h₂
    funext i
    fin_cases i
    · change v 0 = w 0
      linarith
    · exact h₁
    · exact h₂
  rw [hG]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hB

/-- A genuine primitive hexagonal Bravais lattice with the full order-24 holohedry. -/
theorem primitive_hexagonal_actual_example :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      RealBasisHasGram b (primitiveHexagonalGram 1 1) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 24 ∧
      ConventionalCellRealization b .hexagonal := by
  obtain ⟨b, hGram, ⟨e⟩⟩ := integral_gram_stabilizer_realized _ hexagonal_unit_gram_posDef
  have hCard : Nat.card (IntegralGramStabilizer (primitiveHexagonalGram 1 1)) = 24 :=
    primitive_hexagonal_gram_stabilizer_card 1 1 (by norm_num) (by norm_num)
  have hOrder := (Nat.card_congr e).symm.trans hCard
  exact ⟨b, hGram, hOrder, primitive_hexagonal_conventional_cell_of_order24 b hOrder⟩

/-- A genuine R-centred rhombohedral Bravais lattice away from all three cubic
enhancement ratios, with the full order-12 holohedry. -/
theorem rhombohedral_centered_actual_example :
    ∃ b : Module.Basis (Fin 3) ℝ E3,
      RealBasisHasGram b (primitiveRhombohedralGram 3 1) ∧
      Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 12 ∧
      ConventionalCellRealization b .rhombohedral := by
  have hG : (primitiveRhombohedralGram (3 : ℝ) 1).PosDef :=
    (primitive_rhombohedral_gram_posDef 3 1).mpr (by norm_num)
  obtain ⟨b, hGram, ⟨e⟩⟩ := integral_gram_stabilizer_realized _ hG
  have hCard : Nat.card (IntegralGramStabilizer (primitiveRhombohedralGram 3 1)) = 12 :=
    primitive_rhombohedral_gram_stabilizer_card 3 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hOrder := (Nat.card_congr e).symm.trans hCard
  exact ⟨b, hGram, hOrder, rhombohedral_conventional_cell_of_order12 b hOrder⟩

end Coelestis.SolidState
