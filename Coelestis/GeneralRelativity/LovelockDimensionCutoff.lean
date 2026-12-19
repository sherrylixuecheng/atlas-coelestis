import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Dimension cutoff for the Lovelock tensors (GR-43)

In a finite coordinate index set of dimension `n`, the mixed Lovelock tensor of
curvature order `k` uses the generalized Kronecker delta on `2*k+1` indices.
If `n < 2*k+1`, two row indices must coincide in every term of the contraction.
The determinant defining that term's generalized Kronecker delta then vanishes.
The calculation works even for arbitrary arrays of mixed curvature components.

This is the dimension cutoff in Lovelock's construction. The classification of
natural divergence-free tensors and the identification of the first-order
contraction with the Einstein tensor are outside this result.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

open scoped BigOperators

/-- The mixed Lovelock tensor component of order `k`, with curvature components
`R c d e f` representing `R^{cd}{}_{ef}`. The two index lists include the
free indices `a, b` followed by `k` pairs of contracted indices. -/
noncomputable def lovelockTensorComponent {n : ℕ} (k : ℕ)
    (R : Fin n → Fin n → Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  - (1 / 2 ^ (k + 1)) * ∑ u : Fin (2 * k) → Fin n, ∑ v : Fin (2 * k) → Fin n,
    (Matrix.of (fun i j : Fin (2 * k + 1) =>
      if Fin.cons (α := fun _ => Fin n) a u i = Fin.cons (α := fun _ => Fin n) b v j then (1 : ℝ) else 0)).det *
    ∏ r : Fin k, R
      (v ⟨2 * r.val, by have := r.isLt; omega⟩)
      (v ⟨2 * r.val + 1, by have := r.isLt; omega⟩)
      (u ⟨2 * r.val, by have := r.isLt; omega⟩)
      (u ⟨2 * r.val + 1, by have := r.isLt; omega⟩)

/-- Every mixed component vanishes when its determinant has more rows than
available coordinate labels. In dimension four this excludes every order
`k ≥ 2`, including the quadratic Gauss–Bonnet term. -/
theorem lovelockTensorComponent_eq_zero_of_lt {n k : ℕ}
    (hDim : n < 2 * k + 1) (R : Fin n → Fin n → Fin n → Fin n → ℝ)
    (a b : Fin n) : lovelockTensorComponent k R a b = 0 := by
  classical
  unfold lovelockTensorComponent
  rw [mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro u _
  apply Finset.sum_eq_zero
  intro v _
  have hNoninjective : ¬ Function.Injective (Fin.cons (α := fun _ => Fin n) a u) := by
    intro hInj
    have hCard := Fintype.card_le_of_injective (Fin.cons (α := fun _ => Fin n) a u) hInj
    simp only [Fintype.card_fin] at hCard
    exact (Nat.not_le_of_lt hDim) hCard
  obtain ⟨i, j, hEqual, hDistinct⟩ := Function.not_injective_iff.mp hNoninjective
  have hRows :
      (Matrix.of (fun i' j' : Fin (2 * k + 1) =>
        if Fin.cons (α := fun _ => Fin n) a u i' = Fin.cons (α := fun _ => Fin n) b v j' then (1 : ℝ) else 0)) i =
      (Matrix.of (fun i' j' : Fin (2 * k + 1) =>
        if Fin.cons (α := fun _ => Fin n) a u i' = Fin.cons (α := fun _ => Fin n) b v j' then (1 : ℝ) else 0)) j := by
    funext column
    simp only [Matrix.of_apply, hEqual]
  rw [Matrix.det_zero_of_row_eq hDistinct hRows, zero_mul]

end Coelestis.GeneralRelativity
