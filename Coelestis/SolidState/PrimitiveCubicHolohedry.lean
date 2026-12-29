import Coelestis.SolidState.CrystallographicPointGroups
import PhyslibAlpha.CondensedMatter.Crystal.PointGroup.Hypercubic

/-!
# SS-51 · Integral Gram stabilizer of the primitive cubic lattice

The primitive axes are orthogonal with common positive squared length `A`.
An integer matrix preserves the real Gram matrix `A • 1` exactly when it
belongs to the 48-matrix `m-3m` table used by SS-20.

An integral orthogonal matrix induces an automorphism of Physlib's
nearest-neighbour hypercubic graph: its bonded displacement vectors
are exactly those with squared Euclidean length one. The upstream
point-stabilizer classification gives the upper bound of 48. SS-20
supplies 48 distinct Gram isometries, making its finite table exhaustive.

This identifies the primitive cubic case in its primitive basis.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

open CondensedMatter.Crystal

private abbrev CubicMatrix := Matrix (Fin 3) (Fin 3) ℤ

private abbrev CubicIntegralOrthogonal := {M : CubicMatrix // Mᵀ * M = 1}

private abbrev CubicBondStabilizer := (hypercubicGraph 3).pointStabilizer

private theorem cubic_abs_le_mul_self (a : ℤ) : |a| ≤ a * a := by
  rw [← sq, ← sq_abs]
  by_cases h : |a| = 0
  · simp [h]
  · have hNonneg := abs_nonneg a
    have hOne : 1 ≤ |a| := by omega
    simpa only [one_mul, pow_two] using
      mul_le_mul_of_nonneg_right hOne (abs_nonneg a)

private theorem cubic_bond_iff_squared_unit (r : Fin 3 → ℤ) :
    (hypercubicGraph 3).Bonded () () r ↔ r ⬝ᵥ r = 1 := by
  constructor
  · intro h
    obtain ⟨j, hr | hr⟩ := (hypercubic_bonded_iff_exists r).mp h
    · simp [hr, dotProduct, Pi.single_apply]
    · simp [hr, dotProduct, Pi.single_apply]
  · intro h
    have hLe : l1 r ≤ 1 := by
      rw [← h, l1, dotProduct]
      exact Finset.sum_le_sum (fun i _ => cubic_abs_le_mul_self (r i))
    have hExists : ∃ i, r i ≠ 0 := by
      by_contra! hz
      simp [dotProduct, hz] at h
    obtain ⟨i, hi⟩ := hExists
    have hPositive : 0 < l1 r :=
      (abs_pos.mpr hi).trans_le (Finset.single_le_sum (fun j _ => abs_nonneg (r j))
        (Finset.mem_univ i))
    exact (hypercubic_bonded_iff r).mpr (by omega)

private def cubicGramToBond (M : CubicIntegralOrthogonal) : CubicBondStabilizer := by
  let L := Matrix.toLin'OfInv M.property (mul_eq_one_comm.mp M.property)
  refine ⟨Multiplicative.ofAdd L.toAddEquiv, ?_⟩
  intro r
  change (hypercubicGraph 3).Bonded () () (M.val *ᵥ r) ↔ (hypercubicGraph 3).Bonded () () r
  have hn : (M.val *ᵥ r) ⬝ᵥ (M.val *ᵥ r) = r ⬝ᵥ r := by
    rw [← Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, M.property,
      Matrix.one_mulVec]
  rw [cubic_bond_iff_squared_unit, cubic_bond_iff_squared_unit, hn]

private theorem cubicGramToBond_injective : Function.Injective cubicGramToBond := by
  intro M N h
  apply Subtype.ext
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro r
  exact congrArg (fun A : CubicBondStabilizer =>
    (Multiplicative.toAdd A.val : AddAut (Fin 3 → ℤ)) r) h

private theorem cubic_table_is_class : cpgElems (31 : Fin 32) = cpgHolo false := by
  decide +kernel

private theorem cubic_class_gram :
    cpgGramZ (cpgIsHex (31 : Fin 32)) = (2 : ℤ) • (1 : CubicMatrix) := by
  decide +kernel

private theorem cubic_table_orthogonal (M : CubicMatrix) (hM : M ∈ cpgHolo false) :
    Mᵀ * M = 1 := by
  have h := cpg_preserves_gram (31 : Fin 32) M (cubic_table_is_class ▸ hM)
  rw [cubic_class_gram, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at h
  exact smul_right_injective (M := CubicMatrix) (by decide : (2 : ℤ) ≠ 0) h

private theorem cubic_table_card :
    Nat.card {M : CubicMatrix // M ∈ cpgHolo false} = 48 := by
  classical
  let T := (cpgHolo false).toFinset
  let e : {M : CubicMatrix // M ∈ cpgHolo false} ≃ ↥T :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun _ => List.mem_toFinset.symm)
  have hn : (cpgHolo false).Nodup := cubic_table_is_class ▸ cpg_nodup (31 : Fin 32)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (List.toFinset_card_of_nodup hn).trans (by decide +kernel)

private theorem cubic_orthogonal_mem_table (M : CubicMatrix) (hM : Mᵀ * M = 1) :
    M ∈ cpgHolo false := by
  have : Finite CubicBondStabilizer :=
    Finite.of_equiv _ (pointStabilizerEquivSignedPerm (d := 3))
  have hGraph : Nat.card CubicBondStabilizer = 48 := by
    change Nat.card ((hypercubicGraph 3).pointStabilizer) = 48
    rw [← Nat.card_congr ((hypercubicGraph 3).pointGroupEquiv.toEquiv), card_pointGroup_hypercubic]
    decide
  let tableToOrth (N : {M : CubicMatrix // M ∈ cpgHolo false}) : CubicIntegralOrthogonal :=
    ⟨N.val, cubic_table_orthogonal N.val N.property⟩
  have hInjective : Function.Injective tableToOrth := by
    intro N P h
    exact Subtype.ext (congrArg (fun Q : CubicIntegralOrthogonal => Q.val) h)
  have hBijective : Function.Bijective (cubicGramToBond ∘ tableToOrth) :=
    (Nat.bijective_iff_injective_and_card _).mpr
      ⟨cubicGramToBond_injective.comp hInjective, cubic_table_card.trans hGraph.symm⟩
  obtain ⟨N, hN⟩ := hBijective.surjective (cubicGramToBond ⟨M, hM⟩)
  have hEq : tableToOrth N = (⟨M, hM⟩ : CubicIntegralOrthogonal) :=
    cubicGramToBond_injective hN
  have hVal : N.val = M := congrArg (fun Q : CubicIntegralOrthogonal => Q.val) hEq
  exact hVal ▸ N.property

/-- At every positive cubic scale, the integer Gram stabilizer is exactly
the `m-3m` table of SS-20 in the primitive basis. -/
theorem primitive_cubic_gram_stabilizer (A : ℝ) (hA : 0 < A)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * (A • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * cpgCast M =
      A • (1 : Matrix (Fin 3) (Fin 3) ℝ) ↔ M ∈ cpgHolo false := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hcast : ((cpgCast M)ᵀ * cpgCast M = 1) ↔ Mᵀ * M = 1 := by
    rw [← cpgCast_transpose, ← map_mul, ← map_one cpgCast]
    exact cpgCast_injective.eq_iff
  constructor
  · intro h
    exact cubic_orthogonal_mem_table M (hcast.mp (smul_right_injective (Matrix (Fin 3) (Fin 3) ℝ) hA.ne' h))
  · intro h
    rw [hcast.mpr (cubic_table_orthogonal M h)]

/-- The full primitive cubic integral Gram stabilizer has order 48. -/
theorem primitive_cubic_gram_stabilizer_card (A : ℝ) (hA : 0 < A) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ // (cpgCast M)ᵀ *
      (A • (1 : Matrix (Fin 3) (Fin 3) ℝ)) * cpgCast M =
        A • (1 : Matrix (Fin 3) (Fin 3) ℝ)} = 48 := by
  let e := Equiv.subtypeEquiv (Equiv.refl CubicMatrix)
    (fun M => primitive_cubic_gram_stabilizer A hA M)
  exact (Nat.card_congr e).trans cubic_table_card

end Coelestis.SolidState
