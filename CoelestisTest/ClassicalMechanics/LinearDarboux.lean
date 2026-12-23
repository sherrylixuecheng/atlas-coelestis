import Coelestis.ClassicalMechanics.LinearDarboux
import Mathlib.Basic.Real.Basic

/-!
# CM-38 · Tests for the linear Darboux theorem

Non-vacuity: on `ℝ² = (Fin 1 ⊕ Fin 1 → ℝ)` the form `ω(x, y) = xᵀ J y` given by Mathlib's
standard matrix `J` is alternating and nondegenerate, so `exists_darboux_basis` applies.
Known answers: for `n = 1`, `J = [[0, -1], [1, 0]]`; `ω(e_q, e_p) = -1` and `ω(e_p, e_q) = 1`
on the standard basis vectors, i.e. `ω = dp ∧ dq`; the dimension is `2 = 2 · 1`, and the
theorem returns `n = 1`.
-/

namespace Coelestis.ClassicalMechanics.Test

open Matrix Module

/-- The standard symplectic form on `ℝ²`, coordinates `(q, p)`. -/
private noncomputable abbrev ω : LinearMap.BilinForm ℝ (Fin 1 ⊕ Fin 1 → ℝ) :=
  Matrix.toBilin' (J (Fin 1) ℝ)

private lemma ω_apply (x y : Fin 1 ⊕ Fin 1 → ℝ) :
    ω x y = x (Sum.inr 0) * y (Sum.inl 0) - x (Sum.inl 0) * y (Sum.inr 0) := by
  simp [ω, Matrix.toBilin'_apply, J, Fintype.sum_sum_type, Matrix.fromBlocks]
  ring

private lemma ω_isAlt : ω.IsAlt := fun x => by rw [ω_apply]; ring

private lemma ω_nondeg : ω.Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ ?_
  exact (isUnit_det_J (Fin 1) ℝ).ne_zero

/-- Non-vacuity: the hypotheses of the linear Darboux theorem hold together. -/
example : ∃ n : ℕ, finrank ℝ (Fin 1 ⊕ Fin 1 → ℝ) = 2 * n ∧
    ∃ b : Basis (Fin n ⊕ Fin n) ℝ (Fin 1 ⊕ Fin 1 → ℝ),
      LinearMap.BilinForm.toMatrix b ω = J (Fin n) ℝ :=
  exists_darboux_basis ω ω_isAlt ω_nondeg

example : Even (finrank ℝ (Fin 1 ⊕ Fin 1 → ℝ)) := finrank_even_of_symplectic ω ω_isAlt ω_nondeg

/-- Known answer: `J` for one degree of freedom. -/
example : J (Fin 1) ℝ = Matrix.fromBlocks 0 (-1) 1 0 := rfl

/-- Known answer: `ω(e_q, e_p) = -1` and `ω(e_p, e_q) = 1`, i.e. `ω = dp ∧ dq`. -/
example : ω (Pi.single (Sum.inl 0) 1) (Pi.single (Sum.inr 0) 1) = -1 ∧
    ω (Pi.single (Sum.inr 0) 1) (Pi.single (Sum.inl 0) 1) = 1 := by
  simp [J]

end Coelestis.ClassicalMechanics.Test

/-! Four-dimensional phase space with the scaled form 3J: the theorem returns n = 2, and
ω(e_{p₂}, e_{q₂}) = 3. -/
namespace LDTest
open Coelestis.ClassicalMechanics Matrix Module

private noncomputable abbrev ω₄ : LinearMap.BilinForm ℝ (Fin 2 ⊕ Fin 2 → ℝ) :=
  Matrix.toBilin' ((3 : ℝ) • J (Fin 2) ℝ)

private lemma ω₄_isAlt : ω₄.IsAlt := fun x => by
  simp [ω₄, Matrix.toBilin'_apply, J, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.fromBlocks]
  ring

private lemma ω₄_nondeg : ω₄.Nondegenerate := by
  refine LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ ?_
  rw [Matrix.det_smul]
  exact mul_ne_zero (by norm_num) (isUnit_det_J (Fin 2) ℝ).ne_zero

example : ∃ b : Basis (Fin 2 ⊕ Fin 2) ℝ (Fin 2 ⊕ Fin 2 → ℝ),
    LinearMap.BilinForm.toMatrix b ω₄ = J (Fin 2) ℝ := by
  obtain ⟨n, hn, b, hb⟩ := exists_darboux_basis ω₄ ω₄_isAlt ω₄_nondeg
  have h2 : n = 2 := by simp at hn; omega
  subst h2
  exact ⟨b, hb⟩

example : ω₄ (Pi.single (Sum.inr 1) 1) (Pi.single (Sum.inl 1) 1) = 3 := by
  simp [ω₄, J]

end LDTest
