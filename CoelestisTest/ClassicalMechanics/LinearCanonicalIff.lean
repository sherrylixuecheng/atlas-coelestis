import Coelestis.ClassicalMechanics.LinearCanonicalIff

/-!
# Tests for CM-15 (linear maps preserving Hamilton's equations are exactly the symplectic ones)

* Non-vacuity: the identity and `J` itself (one degree of freedom) satisfy every hypothesis of
  the iff, so both directions are exercised on genuine matrices.
* Known answers: `diag(2, 1/2)` has determinant 1 and is symplectic for one degree of
  freedom, hence preserves Hamilton's equations (also through the sharper linear form); the dilation `2 • 1` is invertible but not symplectic, hence fails the
  condition already for linear Hamiltonians; `A = 0` satisfies the condition without being
  symplectic, so the invertibility hypothesis cannot be dropped.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

/-- Non-vacuity: the identity has invertible determinant and preserves Hamilton's equations. -/
example : IsUnit (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).det ∧
    PreservesHamiltonEquations (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :=
  ⟨by simp, (preservesHamiltonEquations_iff_symplectic (by simp)).mpr
    (symplecticGroup (Fin 1) ℝ).one_mem⟩

/-- Non-vacuity: `J` itself (the rotation `(q, p) ↦ (-p, q)`) is invertible and preserves
Hamilton's equations. -/
example : PreservesHamiltonEquations (J (Fin 1) ℝ) :=
  preservesHamiltonEquations_of_symplectic (SymplecticGroup.J_mem (Fin 1) ℝ)

/-- The squeeze `diag(2, 1/2)` on `(q, p)`. -/
private noncomputable def squeeze : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 ((1 / 2 : ℝ) • 1)

/-- Known answer: `diag(2, 1/2)` is symplectic. -/
private theorem squeeze_mem_symplecticGroup : squeeze ∈ symplecticGroup (Fin 1) ℝ := by
  rw [SymplecticGroup.mem_iff, squeeze, J]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_transpose]

/-- Known answer: the squeeze preserves Hamilton's equations for every Hamiltonian. -/
example : PreservesHamiltonEquations squeeze :=
  preservesHamiltonEquations_of_symplectic squeeze_mem_symplecticGroup

/-- Known answer: the squeeze has determinant `2 · (1/2) = 1`. -/
private theorem squeeze_det : squeeze.det = 1 := by
  rw [squeeze, Matrix.det_fromBlocks_zero₂₁]
  norm_num [Matrix.det_smul]

/-- Sharper form applied: the invertible squeeze preserves Hamilton's equations already for
linear Hamiltonians, through `preservesLinearHamiltonEquations_iff_symplectic`. -/
example : PreservesLinearHamiltonEquations squeeze :=
  (preservesLinearHamiltonEquations_iff_symplectic (by rw [squeeze_det]; exact isUnit_one)).mpr
    squeeze_mem_symplecticGroup

/-- Known answer: the dilation `2 • 1` is not symplectic (`(2•1) J (2•1)ᵀ = 4 J ≠ J`). -/
private theorem two_smul_one_not_mem_symplecticGroup :
    (2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉ symplecticGroup (Fin 1) ℝ := by
  rw [SymplecticGroup.mem_iff]
  intro hEq
  have hEntry := congrFun (congrFun hEq (Sum.inr 0)) (Sum.inl 0)
  simp [J] at hEntry
  norm_num at hEntry

/-- Known answer: the dilation `2 • 1` is invertible, yet it fails to preserve Hamilton's
equations even for linear Hamiltonians. -/
example : ¬ PreservesLinearHamiltonEquations
    ((2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
  intro hPres
  have hDet : IsUnit ((2 : ℝ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)).det := by
    rw [det_smul, det_one]
    norm_num
  exact two_smul_one_not_mem_symplecticGroup
    (symplectic_of_preservesLinearHamiltonEquations hDet hPres)

/-- Invertibility matters: the singular map `0` satisfies the condition (with Mathlib's
`0⁻¹ = 0`) but is not symplectic. -/
example : PreservesHamiltonEquations (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∧
    (0 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∉ symplecticGroup (Fin 1) ℝ := by
  refine ⟨(preservesHamiltonEquations_iff_symplectic_or_eq_zero _).mpr (Or.inr rfl), ?_⟩
  intro hMem
  have hDet := SymplecticGroup.symplectic_det hMem
  simp at hDet

end Coelestis.ClassicalMechanics
