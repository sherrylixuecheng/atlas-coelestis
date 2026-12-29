import Coelestis.SolidState.MonoclinicActualArithmeticClassificationAssembly
import Coelestis.SolidState.TriclinicMonoclinicExampleRealizationAssembly

/-!
# Exact monoclinic examples in the canonical arithmetic frames (SS-11)

The common conventional frame of the primitive and base-centred examples
has the verified rationally independent monoclinic Gram form. Its four
integral Gram symmetries are coordinate signs in the standard `2/m`
table. They preserve both exact grids, and their lifts exhaust the physical
order-four groups.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false
open scoped Matrix RealInnerProductSpace

namespace Coelestis.SolidState

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "V3" => (Fin 3 → ℝ)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ
local notation "Z3" => Matrix (Fin 3) (Fin 3) ℤ
local notation "Basis3" => Module.Basis (Fin 3) ℝ E3

private lemma mono_table_lifts (b d : Basis3) (g : Fin 4 → ℝ) (base : Bool)
    (hg : LinearIndependent ℚ g) (hd : RealBasisHasGram d (monoclinicGram g))
    (hPoints : ∀ v : V3, d.equivFun.symm v ∈ Submodule.span ℤ (Set.range b) ↔
      v ∈ orthoNormalizedGrid (monoclinicArithmeticOffsets base))
    (hCard : Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4) :
    ActualMonoclinicArithmeticModel (Submodule.span ℤ (Set.range b)) base := by
  let L := Submodule.span ℤ (Set.range b)
  let F := d.equivFun.symm
  have hGrid : F '' orthoNormalizedGrid (monoclinicArithmeticOffsets base) = (L : Set E3) := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hPoints v).mpr hv
    · intro hx
      obtain ⟨v, rfl⟩ := F.surjective x
      exact ⟨v, (hPoints v).mp hx, rfl⟩
  have hHex : cpgIsHex 4 = false := by decide +kernel
  have hEmbed (M : Z3) : cpgEmbed (cpgIsHex 4) M = cpgCast M := by
    simp [cpgEmbed, hHex, cpgBasis]
  have hMembers : (cpgElems 4).toFinset =
      ({1, -1, monoclinicAxialReflection, -monoclinicAxialReflection} : Finset Z3) := by decide +kernel
  have hSigns : (cpgElems 4).all (fun M => decide
      (∃ s : Fin 3 → Bool, M = Matrix.diagonal (fun i => if s i then (-1 : ℤ) else 1))) = true := by
    decide +kernel
  have hTable {A : M3} (hA : A ∈ cpgRealSet 4) :
      ∃ M ∈ (cpgElems 4).toFinset, A = cpgCast M := by
    rw [cpgRealSet, cpgRealFinset, Finset.coe_image] at hA
    obtain ⟨M, hM, rfl⟩ := hA
    exact ⟨M, hM, hEmbed M⟩
  have : Finite (LatticeIsometry L) := Nat.finite_of_card_ne_zero (by change Nat.card (LatticeIsometry L) = 4 at hCard; omega)
  refine ⟨F, hGrid, conventional_grid_actions_of_holohedry_order L F _ _ hGrid ?_ ?_ ?_⟩
  · intro A hA
    obtain ⟨M, hM, rfl⟩ := hTable hA
    obtain ⟨s, rfl⟩ := of_decide_eq_true (List.all_eq_true.mp hSigns M (List.mem_toFinset.mp hM))
    have hDiag : cpgCast (Matrix.diagonal (fun i => if s i then (-1 : ℤ) else 1)) =
        Matrix.diagonal (fun i => if s i then (-1 : ℝ) else 1) := by
      ext i j
      by_cases hij : i = j <;> cases hs : s i <;>
        simp [cpgCast_apply, Matrix.diagonal_apply, hij, hs]
    have hAction : (fun v : V3 => cpgCast (Matrix.diagonal (fun i => if s i then (-1 : ℤ) else 1)) *ᵥ v) =
        orthoSign s := by
      rw [hDiag]
      funext v i
      rw [Matrix.mulVec_diagonal]
      cases hs : s i <;> simp [orthoSign, hs]
    rw [hAction, normalized_half_grid_sign_image]
  · intro A hA v w
    obtain ⟨M, hM, rfl⟩ := hTable hA
    have hG := (monoclinic_primitive_gram_stabilizer g hg M).mpr
      (by simpa only [hMembers, Finset.mem_insert, Finset.mem_singleton] using hM)
    change ⟪d.equivFun.symm (cpgCast M *ᵥ v), d.equivFun.symm (cpgCast M *ᵥ w)⟫ =
      ⟪d.equivFun.symm v, d.equivFun.symm w⟫
    rw [hd, hd]
    calc
      (cpgCast M *ᵥ w) ⬝ᵥ (monoclinicGram g *ᵥ (cpgCast M *ᵥ v)) =
          w ⬝ᵥ ((cpgCast M)ᵀ *ᵥ (monoclinicGram g *ᵥ (cpgCast M *ᵥ v))) := by
        rw [dotProduct_comm (cpgCast M *ᵥ w), Matrix.dotProduct_transpose_mulVec]
      _ = _ := by
        rw [Matrix.mulVec_mulVec (cpgCast M *ᵥ v) (cpgCast M)ᵀ (monoclinicGram g),
          Matrix.mulVec_mulVec v ((cpgCast M)ᵀ * monoclinicGram g) (cpgCast M), hG]
  · rw [cpgRealSet, Set.ncard_coe_finset, cpgRealFinset_card, hCard]
    decide +kernel

/-- The exact monoclinic examples realize both classified types in their
canonical conventional arithmetic frames. -/
theorem monoclinic_arithmetic_labels_realized (base : Bool) :
    ∃ b : Basis3, Nat.card (LatticeIsometry (Submodule.span ℤ (Set.range b))) = 4 ∧
      ActualMonoclinicArithmeticModel (Submodule.span ℤ (Set.range b)) base := by
  obtain ⟨g, b, c, hg, hd, _, hB, hC, hPGrid, hCGrid⟩ :=
    monoclinic_primitive_centered_actual_examples
  cases base
  · exact ⟨b, hB, mono_table_lifts b b g false hg hd hPGrid hB⟩
  · exact ⟨c, hC, mono_table_lifts c b g true hg hd hCGrid hC⟩

end Coelestis.SolidState
