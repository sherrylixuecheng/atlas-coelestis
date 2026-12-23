import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Coelestis.SolidState.PlanarLatticePacking

/-! # Planar lattice packing checks
Two full lattices of `EuclideanSpace ℝ (Fin 2)`, each the `ℤ`-span of an `ℝ`-basis:

* the square lattice `ℤ e₀ + ℤ e₁`: cell area `1`, minimal distance `1`, disks of radius `1/2`
  pack with density `π/4 < π/√12` (non-vacuity of the packing hypotheses, strict inequality);
* the hexagonal lattice `ℤ e₀ + ℤ (e₀/2 + (√3/2) e₁)`: cell area `√3/2`, disks of radius `1/2`
  pack with density exactly `π/√12` (known answer), so the bound is attained and the
  equality-case hypotheses hold together. -/

namespace CoelestisTest.SolidState

open Coelestis.SolidState Submodule
open scoped RealInnerProductSpace

local notation "𝐞" => EuclideanSpace.basisFun (Fin 2) ℝ

private lemma packing_e_norm (i : Fin 2) : ‖𝐞 i‖ = 1 := (𝐞).orthonormal.1 i

private lemma packing_e_inner_self (i : Fin 2) : ⟪𝐞 i, 𝐞 i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, packing_e_norm]
  norm_num

private lemma packing_e_inner01 : ⟪𝐞 0, 𝐞 1⟫ = 0 := (𝐞).orthonormal.2 (by decide)

private lemma packing_e_inner10 : ⟪𝐞 1, 𝐞 0⟫ = 0 := by
  rw [real_inner_comm]
  exact packing_e_inner01

/-! ## Square lattice -/

/-- The standard basis, as an `ℝ`-basis of the plane. -/
private noncomputable abbrev packingSquareB : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (𝐞).toBasis

private lemma packing_square_coe (i : Fin 2) :
    ((packingSquareB.restrictScalars ℤ i : span ℤ (Set.range packingSquareB)) :
      EuclideanSpace ℝ (Fin 2)) = 𝐞 i :=
  Module.Basis.restrictScalars_apply (R := ℤ) (b := packingSquareB) i

private lemma packing_square_cellArea : cellArea (packingSquareB.restrictScalars ℤ) = 1 := by
  unfold cellArea latticeGramDet
  rw [packing_square_coe, packing_square_coe, packing_e_inner_self, packing_e_inner_self,
    packing_e_inner01]
  norm_num

/-- Non-vacuity: disks of radius `1/2` on the square lattice do not overlap. -/
private lemma packing_square_pack :
    ∀ x : span ℤ (Set.range packingSquareB), x ≠ 0 →
      2 * (1 / 2 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖ := by
  intro x hx
  have h := reduced_basis_norm_le (packingSquareB.restrictScalars ℤ)
    (le_of_eq (by rw [packing_square_coe, packing_square_coe, packing_e_norm, packing_e_norm]))
    (by rw [packing_square_coe, packing_square_coe, packing_e_inner01, packing_e_norm]; norm_num)
    x hx
  rw [packing_square_coe, packing_e_norm] at h
  linarith

example : 2 * Real.sqrt 3 * (1 / 2 : ℝ) ^ 2 ≤ cellArea (packingSquareB.restrictScalars ℤ) :=
  two_sqrt_three_mul_sq_le_cellArea _ _ (1 / 2) (by norm_num) packing_square_pack

/-- The square lattice packs strictly below the bound: `π/4 < π/√12`. -/
example : Real.pi * (1 / 2 : ℝ) ^ 2 / cellArea (packingSquareB.restrictScalars ℤ) <
    Real.pi / Real.sqrt 12 := by
  rw [packing_square_cellArea, show Real.pi * (1 / 2 : ℝ) ^ 2 / 1 = Real.pi / 4 by ring]
  have h12 : Real.sqrt 12 < 4 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  exact div_lt_div_of_pos_left Real.pi_pos (Real.sqrt_pos.mpr (by norm_num)) h12

/-! ## Hexagonal lattice -/

/-- Second hexagonal basis vector `e₀/2 + (√3/2) e₁`. -/
private noncomputable abbrev packingHexV : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • 𝐞 0 + (Real.sqrt 3 / 2) • 𝐞 1

private lemma packing_hex_inner0 : ⟪𝐞 0, packingHexV⟫ = 1 / 2 := by
  simp only [packingHexV, inner_add_right, real_inner_smul_right, packing_e_inner_self,
    packing_e_inner01]
  ring

private lemma packing_hex_inner_self : ⟪packingHexV, packingHexV⟫ = 1 := by
  simp only [packingHexV, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, packing_e_inner_self, packing_e_inner01, packing_e_inner10]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  linear_combination (1 / 4 : ℝ) * h3

private lemma packing_hex_norm : ‖packingHexV‖ = 1 := by
  have h := real_inner_self_eq_norm_sq packingHexV
  rw [packing_hex_inner_self] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact h.symm)

private lemma packing_hex_linearIndependent : LinearIndependent ℝ ![𝐞 0, packingHexV] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (fun x => ⟪𝐞 1, x⟫) hst
  have h0 := congrArg (fun x => ⟪𝐞 0, x⟫) hst
  simp only [packingHexV, inner_add_right, real_inner_smul_right, inner_zero_right,
    packing_e_inner_self, packing_e_inner01, packing_e_inner10] at h0 h1
  have ht : t = 0 := by
    have hMul : t * (Real.sqrt 3 / 2) = 0 := by linarith [h1]
    exact (mul_eq_zero.mp hMul).resolve_right (by positivity)
  subst ht
  constructor
  · linarith [h0]
  · rfl

/-- The hexagonal `ℝ`-basis of the plane. -/
private noncomputable abbrev packingHexB : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  basisOfLinearIndependentOfCardEqFinrank packing_hex_linearIndependent (by simp)

private lemma packing_hex_coe0 :
    ((packingHexB.restrictScalars ℤ 0 : span ℤ (Set.range packingHexB)) :
      EuclideanSpace ℝ (Fin 2)) = 𝐞 0 :=
  (Module.Basis.restrictScalars_apply (R := ℤ) (b := packingHexB) 0).trans
    (by simp [packingHexB])

private lemma packing_hex_coe1 :
    ((packingHexB.restrictScalars ℤ 1 : span ℤ (Set.range packingHexB)) :
      EuclideanSpace ℝ (Fin 2)) = packingHexV :=
  (Module.Basis.restrictScalars_apply (R := ℤ) (b := packingHexB) 1).trans
    (by simp [packingHexB])

private lemma packing_hex_eq :
    ‖((packingHexB.restrictScalars ℤ 0 : span ℤ (Set.range packingHexB)) :
      EuclideanSpace ℝ (Fin 2))‖ =
      ‖((packingHexB.restrictScalars ℤ 1 : span ℤ (Set.range packingHexB)) :
        EuclideanSpace ℝ (Fin 2))‖ := by
  rw [packing_hex_coe0, packing_hex_coe1, packing_e_norm, packing_hex_norm]

private lemma packing_hex_gram :
    2 * |⟪((packingHexB.restrictScalars ℤ 0 : span ℤ (Set.range packingHexB)) :
      EuclideanSpace ℝ (Fin 2)),
      ((packingHexB.restrictScalars ℤ 1 : span ℤ (Set.range packingHexB)) :
        EuclideanSpace ℝ (Fin 2))⟫| =
      ‖((packingHexB.restrictScalars ℤ 0 : span ℤ (Set.range packingHexB)) :
        EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
  rw [packing_hex_coe0, packing_hex_coe1, packing_hex_inner0, packing_e_norm,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- Known answer: the hexagonal cell area is `√3/2`. -/
example : cellArea (packingHexB.restrictScalars ℤ) = Real.sqrt 3 / 2 := by
  rw [hexagonal_cellArea _ packing_hex_eq packing_hex_gram, packing_hex_coe0, packing_e_norm]
  ring

/-- Known answer: disks of radius `1/2` on the hexagonal lattice do not overlap and fill the
plane with density exactly `π/√12`. -/
private lemma packing_hex_density :
    (∀ x : span ℤ (Set.range packingHexB), x ≠ 0 →
      2 * (1 / 2 : ℝ) ≤ ‖(x : EuclideanSpace ℝ (Fin 2))‖) ∧
      Real.pi * (1 / 2 : ℝ) ^ 2 / cellArea (packingHexB.restrictScalars ℤ) =
        Real.pi / Real.sqrt 12 := by
  have h := hexagonal_packing_density_eq _ packing_hex_eq packing_hex_gram
  rw [packing_hex_coe0, packing_e_norm] at h
  exact h

/-- Non-vacuity of the equality case: the rigidity hypotheses hold for the hexagonal lattice. -/
example : ∃ c : Module.Basis (Fin 2) ℤ (span ℤ (Set.range packingHexB)),
    ‖((c 0 : span ℤ (Set.range packingHexB)) : EuclideanSpace ℝ (Fin 2))‖ = 2 * (1 / 2 : ℝ) ∧
      ‖((c 1 : span ℤ (Set.range packingHexB)) : EuclideanSpace ℝ (Fin 2))‖ = 2 * (1 / 2 : ℝ) ∧
      2 * |⟪((c 0 : span ℤ (Set.range packingHexB)) : EuclideanSpace ℝ (Fin 2)),
        ((c 1 : span ℤ (Set.range packingHexB)) : EuclideanSpace ℝ (Fin 2))⟫| =
        ‖((c 0 : span ℤ (Set.range packingHexB)) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 := by
  refine reduced_basis_hexagonal_of_cellArea_eq _ (packingHexB.restrictScalars ℤ) (1 / 2)
    (by norm_num) packing_hex_density.1 ?_
  rw [hexagonal_cellArea _ packing_hex_eq packing_hex_gram, packing_hex_coe0, packing_e_norm]
  ring

end CoelestisTest.SolidState
