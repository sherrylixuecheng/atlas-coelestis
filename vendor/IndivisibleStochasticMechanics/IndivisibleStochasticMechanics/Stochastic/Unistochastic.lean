/-
Copyright (c) 2026 Indivisible Stochastic Mechanics contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IndivisibleStochasticMechanics.Stochastic.Basic

/-!
# Unistochastic matrices and the Born-rule representation

The bridge between indivisible stochastic processes and Hilbert-space quantum theory is
the observation that a stochastic matrix can be written entrywise as a squared modulus

  `Γ i j = ‖Θ i j‖²`,

for some complex matrix `Θ` (a *Born representation*). When `Θ` can be chosen unitary,
`Γ` is called *unistochastic*. Unitary time evolution `U(t)` of a quantum system therefore
induces the stochastic transition matrices `Γ(t) i j = ‖U(t) i j‖²` of Barandes'
correspondence.

## Main definitions

* `ISM.IsBornRep Γ Θ`: `Θ` is a Born representation of `Γ`.
* `ISM.IsUnistochastic Γ`: `Γ` has a unitary Born representation.

## Main results

* `ISM.IsUnistochastic.mem_colStochastic`: every unistochastic matrix is stochastic.

* `ISM.isBornRep_sqrt`: every stochastic matrix has the Born representation `√Γ`.
* `ISM.not_isUnistochastic_nonUnistochastic`: a stochastic matrix that is not unistochastic.

## References

* J. A. Barandes, *The Stochastic-Quantum Theorem*, arXiv:2309.03085.
-/

@[expose] public section

open Matrix

namespace ISM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Θ` is a Born representation of `Γ`: `Γ i j = ‖Θ i j‖²` for all `i, j`. -/
def IsBornRep (Γ : Matrix n n ℝ) (Θ : Matrix n n ℂ) : Prop :=
  ∀ i j, Γ i j = ‖Θ i j‖ ^ 2

/-- `Γ` is *unistochastic* if it admits a unitary Born representation. -/
def IsUnistochastic (Γ : Matrix n n ℝ) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup n ℂ, IsBornRep Γ U

/-- The columns of a unitary matrix are unit vectors: `∑ i, ‖U i j‖² = 1`. -/
theorem unitary_col_normSq_sum {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (j : n) : ∑ i, ‖U i j‖ ^ 2 = 1 := by
  -- `(Uᴴ * U) j j = ∑ i, conj (U i j) * U i j = 1`.
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.star_def,
    Complex.conj_mul'] at h
  exact_mod_cast h

/-- The rows of a unitary matrix are unit vectors. -/
theorem unitary_row_normSq_sum {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (i : n) :
    ∑ k, ‖U i k‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.star_def,
    Complex.mul_conj'] at h
  exact_mod_cast h

/-- Every unistochastic matrix is stochastic. -/
theorem IsUnistochastic.mem_colStochastic {Γ : Matrix n n ℝ} (h : IsUnistochastic Γ) :
    Γ ∈ colStochastic ℝ n := by
  obtain ⟨U, hU, hΓ⟩ := h
  refine mem_colStochastic_iff_sum.mpr ⟨fun i j => ?_, fun j => ?_⟩
  · rw [hΓ i j]; positivity
  · rw [Finset.sum_congr rfl fun i _ => hΓ i j]; exact unitary_col_normSq_sum hU j

omit [Fintype n] [DecidableEq n] in
/-- **Every stochastic matrix has a Born representation**, `Θᵢⱼ = √Γᵢⱼ` (Barandes,
arXiv:2309.03085). The point is that a Born representation need not be unitary: being
unistochastic is a much stronger property. -/
theorem isBornRep_sqrt {Γ : Matrix n n ℝ} (hΓ : ∀ i j, 0 ≤ Γ i j) :
    IsBornRep Γ (Matrix.of fun i j => (Real.sqrt (Γ i j) : ℂ)) := fun i j => by
  simp [Complex.norm_real, Real.sq_sqrt (hΓ i j)]

/-- A `3 × 3` stochastic matrix that is not unistochastic. -/
noncomputable def nonUnistochastic : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, 0, 1 / 2; 1 / 2, 1 / 2, 0; 0, 1 / 2, 1 / 2]

theorem nonUnistochastic_mem_colStochastic : nonUnistochastic ∈ colStochastic ℝ (Fin 3) := by
  refine mem_colStochastic_iff_sum.mpr ⟨fun i j => ?_, fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [nonUnistochastic]
  · fin_cases j <;> simp [nonUnistochastic, Fin.sum_univ_three] <;> norm_num

/-- **Not every stochastic matrix is unistochastic.** The first two columns of
`nonUnistochastic` overlap only in row `1`, so any unitary `U` with `‖U‖² = Γ` would have
`⟨col₀, col₁⟩ = conj(U₁₀) U₁₁ ≠ 0`. -/
theorem not_isUnistochastic_nonUnistochastic : ¬ IsUnistochastic nonUnistochastic := by
  rintro ⟨U, hU, hΓ⟩
  have h := congr_fun (congr_fun (mem_unitaryGroup_iff'.mp hU) 0) 1
  have z20 : U 2 0 = 0 := by
    have := hΓ 2 0
    simp [nonUnistochastic] at this
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (U 2 0)])
  have z01 : U 0 1 = 0 := by
    have := hΓ 0 1
    simp [nonUnistochastic] at this
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (U 0 1)])
  have n10 := hΓ 1 0
  have n11 := hΓ 1 1
  simp [nonUnistochastic] at n10 n11
  simp only [star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_three,
    Matrix.one_apply] at h
  rw [z20, z01] at h
  simp at h
  rcases h with h | h <;> simp [h] at n10 n11

end ISM
