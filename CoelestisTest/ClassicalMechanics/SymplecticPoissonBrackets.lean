import Coelestis.ClassicalMechanics.SymplecticPoissonBrackets

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Matrix

example : ∀ u v : (Fin 1 ⊕ Fin 1) → ℝ,
    ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ *ᵥ u) ⬝ᵥ
      (J (Fin 1) ℝ *ᵥ ((1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)ᵀ *ᵥ v)) =
        u ⬝ᵥ (J (Fin 1) ℝ *ᵥ v) :=
  (symplectic_iff_preserves_poisson_pairing 1).mp (Submonoid.one_mem _)

/-- The shear `q' = q, p' = q + p`, a nontrivial symplectic matrix. -/
private def shear : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 1 0 1 1

/-- The dilation `q' = 2q, p' = p`, which scales the symplectic form by `2`. -/
private def dilate : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 2 0 0 1

private lemma shear_mem : shear ∈ symplecticGroup (Fin 1) ℝ := by
  rw [SymplecticGroup.mem_iff]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [shear, J, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_transpose,
      Matrix.one_apply]

/-- The shear preserves every canonical Poisson pairing. -/
example : ∀ u v : (Fin 1 ⊕ Fin 1) → ℝ,
    (shearᵀ *ᵥ u) ⬝ᵥ (J (Fin 1) ℝ *ᵥ (shearᵀ *ᵥ v)) = u ⬝ᵥ (J (Fin 1) ℝ *ᵥ v) :=
  (symplectic_iff_preserves_poisson_pairing shear).mp shear_mem

/-- Converse direction: the dilation is not symplectic, so some pairing changes. -/
example : ¬ ∀ u v : (Fin 1 ⊕ Fin 1) → ℝ,
    (dilateᵀ *ᵥ u) ⬝ᵥ (J (Fin 1) ℝ *ᵥ (dilateᵀ *ᵥ v)) = u ⬝ᵥ (J (Fin 1) ℝ *ᵥ v) := by
  rw [← symplectic_iff_preserves_poisson_pairing, SymplecticGroup.mem_iff]
  intro h
  have h01 := congrFun (congrFun h (Sum.inl 0)) (Sum.inr 0)
  simp [dilate, J, Matrix.mul_apply, Fintype.sum_sum_type, fromBlocks_transpose,
    Matrix.ofNat_apply] at h01

end Coelestis.ClassicalMechanics
