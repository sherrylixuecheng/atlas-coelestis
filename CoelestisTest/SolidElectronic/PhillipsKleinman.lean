import Coelestis.SolidElectronic.PhillipsKleinman
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

namespace Coelestis.SolidElectronic.PhillipsKleinmanTest

open scoped InnerProductSpace
open Coelestis.SolidElectronic

/-! Two-level model on `ℂ²`: `H = 2·1 − 3 |e₀⟩⟨e₀|`, one core state `e₀` with `E₀ = −1`,
one valence state `e₁` with energy `2`. -/

private abbrev V2 := EuclideanSpace ℂ (Fin 2)

private noncomputable def b : OrthonormalBasis (Fin 2) ℂ V2 := EuclideanSpace.basisFun (Fin 2) ℂ

private theorem b_orthonormal : Orthonormal ℂ b := b.orthonormal

private theorem inner_b00 : ⟪b 0, b 0⟫_ℂ = 1 := by
  rw [orthonormal_iff_ite.mp b_orthonormal, if_pos rfl]

private theorem inner_b01 : ⟪b 0, b 1⟫_ℂ = 0 :=
  b_orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

private noncomputable def core : Fin 1 → V2 := fun _ => b 0

private def Ecore : Fin 1 → ℝ := fun _ => -1

private noncomputable def Hmat : V2 →ₗ[ℂ] V2 :=
  (2 : ℂ) • (1 : V2 →ₗ[ℂ] V2) -
    (3 : ℂ) • ((InnerProductSpace.rankOne ℂ (b 0) (b 0) : V2 →L[ℂ] V2) : V2 →ₗ[ℂ] V2)

private theorem Hmat_apply (x : V2) : Hmat x = (2 : ℂ) • x - (3 : ℂ) • (⟪b 0, x⟫_ℂ • b 0) := by
  simp only [Hmat, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
    ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply]

private theorem core_orthonormal : Orthonormal ℂ core :=
  b_orthonormal.comp (fun _ : Fin 1 => (0 : Fin 2)) (Function.injective_of_subsingleton _)

private theorem Hmat_symm : Hmat.IsSymmetric := by
  unfold Hmat
  exact (LinearMap.IsSymmetric.smul (c := (2 : ℂ)) (Complex.conj_ofNat 2)
      LinearMap.IsSymmetric.one).sub
    (LinearMap.IsSymmetric.smul (c := (3 : ℂ)) (Complex.conj_ofNat 3)
      (InnerProductSpace.isSymmetric_rankOne_self (b 0)))

private theorem Hmat_core (i : Fin 1) : Hmat (core i) = (Ecore i : ℂ) • core i := by
  simp only [core, Ecore, Hmat_apply, inner_b00, one_smul]
  rw [← sub_smul]
  norm_num

private theorem Hmat_b1 : Hmat (b 1) = ((2 : ℝ) : ℂ) • b 1 := by
  rw [Hmat_apply, inner_b01, zero_smul, smul_zero, sub_zero]
  norm_num

private theorem b1_ne_zero : b 1 ≠ 0 := b_orthonormal.ne_zero 1

/-- Non-vacuity: every hypothesis of `pk_valence_iff_of_symmetric` holds together, and its
left side is realised, so the PK problem at `E = 2` has a solution with nonzero valence part. -/
example : ∃ φ : V2, pkHamiltonian Hmat core Ecore 2 φ = ((2 : ℝ) : ℂ) • φ ∧
    valencePart core φ ≠ 0 :=
  (pk_valence_iff_of_symmetric Hmat_symm core_orthonormal Hmat_core
    (fun i => by norm_num [Ecore])).mp ⟨b 1, b1_ne_zero, Hmat_b1⟩

/-- Known answer: `V_PK(2) e₀ = (2 − (−1)) e₀ = 3 e₀`. -/
example : pkPotential core Ecore 2 (b 0) = (3 : ℂ) • b 0 := by
  rw [pkPotential_apply, Fin.sum_univ_one]
  simp only [core, Ecore, inner_b00, one_smul]
  norm_num

/-- Known answer: the valence part of `e₁ + 5 e₀` is `e₁`. -/
example : valencePart core (b 1 + (5 : ℂ) • b 0) = b 1 := by
  simp only [valencePart, corePart, Fin.sum_univ_one, core, inner_add_right, inner_smul_right,
    inner_b00, inner_b01, mul_one, zero_add]
  exact add_sub_cancel_right _ _

/-- Known answer: the core state is lifted to the trial energy, `H_PK(2) e₀ = 2 e₀`, while
`H e₀ = −e₀`. -/
example : pkHamiltonian Hmat core Ecore 2 (b 0) = ((2 : ℝ) : ℂ) • b 0 :=
  pk_core core_orthonormal Hmat_core 2 0

end Coelestis.SolidElectronic.PhillipsKleinmanTest
