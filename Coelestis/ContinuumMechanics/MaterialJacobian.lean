import Mathlib

/-!
# Material Jacobian identity in arbitrary finite dimension (FL-25)

Suppose the entries of the deformation gradient F are differentiable
along a material path and satisfy F′ = L F. Differentiate the Leibniz
determinant, collect column replacements and use row multilinearity
through transposition. The determinant derivative is tr(L) det(F) even
for a singular matrix. The local gradient evolution is supplied. The
change of variables and differentiation of a moving-volume integral
require additional flow hypotheses.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Matrix
open scoped BigOperators Matrix

/-- Differentiation of the determinant replaces one column at a time. -/
theorem material_det_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℝ) (G : Matrix ι ι ℝ) (t : ℝ)
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) (G i j) t) :
    HasDerivAt (fun s => (F s).det)
      (∑ j, ((F t).updateCol j (fun i => G i j)).det) t := by
  let P (σ : Equiv.Perm ι) (j : ι) : ℝ :=
    (∏ k ∈ Finset.univ.erase j, F t (σ k) k) * G (σ j) j
  have hder : HasDerivAt (fun s => (F s).det)
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ j, P σ j) t := by
    simp only [Matrix.det_apply']
    apply HasDerivAt.fun_sum
    intro σ _
    apply HasDerivAt.const_mul
    have hp := HasDerivAt.fun_finsetProd (u := Finset.univ) (fun j _ => hF (σ j) j)
    simpa only [P, smul_eq_mul] using hp
  refine hder.congr_deriv ?_
  calc
    (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ j, P σ j) =
        ∑ j, ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * P σ j := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.det_apply']
      apply Finset.sum_congr rfl
      intro σ _
      congr 1
      rw [← Finset.prod_erase_mul Finset.univ
        (fun k => (F t).updateCol j (fun i => G i j) (σ k) k) (Finset.mem_univ j),
        Matrix.updateCol_self]
      unfold P
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hk)]

/-- Jacobi's evolution identity for a material deformation gradient. -/
theorem material_jacobian_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ℝ → Matrix ι ι ℝ) (L : Matrix ι ι ℝ) (t : ℝ)
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) ((L * F t) i j) t) :
    HasDerivAt (fun s => (F s).det) (L.trace * (F t).det) t := by
  have hT (i j : ι) : HasDerivAt (fun s => (F s)ᵀ i j) (((F t)ᵀ * Lᵀ) i j) t := by
    rw [← Matrix.transpose_mul]
    exact hF j i
  have h := material_det_hasDerivAt (fun s => (F s)ᵀ) ((F t)ᵀ * Lᵀ) t hT
  have hCol (j : ι) :
      ((F t)ᵀ.updateCol j (fun i => ((F t)ᵀ * Lᵀ) i j)).det =
        L j j * (F t).det := by
    rw [show (fun i => ((F t)ᵀ * Lᵀ) i j) =
      (fun i => ∑ k, (Lᵀ k j) • (F t)ᵀ i k) by
      funext i
      simp [Matrix.mul_apply, smul_eq_mul, mul_comm]]
    rw [Matrix.det_updateCol_sum, Matrix.det_transpose] <;> rfl
  simp only [Matrix.det_transpose, hCol, ← Finset.sum_mul, Matrix.trace] at h
  exact h

end Coelestis.ContinuumMechanics
