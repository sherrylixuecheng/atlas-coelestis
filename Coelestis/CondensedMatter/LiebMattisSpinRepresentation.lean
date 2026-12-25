import Mathlib

/-!
# CD-22 · The spin-S representation of su(2) on `Fin (2S + 1)`

Theory: the irreducible spin-`S` representation used for the general-spin Lieb–Mattis theorem
(Lieb and Mattis, 1962). This module supplies only the single-site representation.

Setting: dimension `d = 2S + 1 ≥ 1` (so `S ∈ ½ℕ`), real matrices indexed by `Fin d`, basis
vector `i` of magnetization `m_i = S - i` (`i = 0` is the top state). The standard matrices are
* `S^z = diag(S - i)` (`spinZ d`),
* `S⁺` with entry `√(j (d - j))` from basis vector `j` to `j - 1` (`spinPlus d`); with
  `m = m_j` this is `√((S - m)(S + m + 1))`,
* `S⁻ = (S⁺)ᵀ` (`spinMinus d`).

Proved: the su(2) relations `[S⁺, S⁻] = 2 S^z`, `[S^z, S⁺] = S⁺`, `[S^z, S⁻] = -S⁻`, and the
Casimir `S⁻S⁺ + S^z(S^z + 1) = S(S + 1)`, with `S = (d - 1)/2`.

Not covered: the many-site tensor product, its Heisenberg Hamiltonian, the Marshall sign rule
and Perron–Frobenius step for general spin, and the general-spin Lieb–Mattis theorem.

Catalogue id: CD-22. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false
open Matrix Finset

namespace Coelestis.CondensedMatter

/-- `S^z = diag(S - i)` with `S = (d - 1)/2`. -/
noncomputable def spinZ (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  diagonal fun i => ((d : ℝ) - 1) / 2 - i

/-- `S⁺`: entry `√(j (d - j))` in row `j - 1`, column `j`. -/
noncomputable def spinPlus (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if (i : ℕ) + 1 = j then Real.sqrt ((j : ℝ) * ((d : ℝ) - j)) else 0

/-- `S⁻ = (S⁺)ᵀ`. -/
noncomputable def spinMinus (d : ℕ) : Matrix (Fin d) (Fin d) ℝ := (spinPlus d)ᵀ

private lemma sqrt_sq_entry {d : ℕ} (j : ℕ) (hj : j ≤ d) :
    Real.sqrt ((j : ℝ) * ((d : ℝ) - j)) * Real.sqrt ((j : ℝ) * ((d : ℝ) - j)) =
      (j : ℝ) * ((d : ℝ) - j) := by
  apply Real.mul_self_sqrt
  have : (j : ℝ) ≤ d := by exact_mod_cast hj
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- Diagonal of `S⁺S⁻`: `(i + 1)(d - i - 1)`; off-diagonal zero. -/
private lemma plus_minus_apply (d : ℕ) (i k : Fin d) :
    (spinPlus d * spinMinus d) i k =
      if i = k then ((i : ℝ) + 1) * ((d : ℝ) - i - 1) else 0 := by
  rw [Matrix.mul_apply]
  simp only [spinMinus, transpose_apply, spinPlus, ite_mul, mul_ite, zero_mul, mul_zero]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl]
    by_cases hi : (i : ℕ) + 1 < d
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hi⟩]
      · simp only [if_true, Fin.val_mk]
        rw [sqrt_sq_entry _ hi.le]
        push_cast; ring
      · intro j _ hj
        have : ¬ ((i : ℕ) + 1 = j) := fun h => hj (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    · have hd : (i : ℝ) + 1 = d := by
        have := i.2; exact_mod_cast (by omega : (i : ℕ) + 1 = d)
      rw [Finset.sum_eq_zero]
      · rw [show (d : ℝ) - i - 1 = 0 by linarith]; ring
      · intro j _
        have : ¬ ((i : ℕ) + 1 = j) := fun h => by have := j.2; omega
        simp [this]
  · rw [if_neg hik]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h1 : (i : ℕ) + 1 = j
    · have h2 : ¬ ((k : ℕ) + 1 = j) := fun h2 => hik (Fin.ext (by omega))
      simp [h1, h2]
    · simp [h1]

/-- Diagonal of `S⁻S⁺`: `i (d - i)`; off-diagonal zero. -/
private lemma minus_plus_apply (d : ℕ) (i k : Fin d) :
    (spinMinus d * spinPlus d) i k = if i = k then (i : ℝ) * ((d : ℝ) - i) else 0 := by
  rw [Matrix.mul_apply]
  simp only [spinMinus, transpose_apply, spinPlus, ite_mul, mul_ite, zero_mul, mul_zero]
  by_cases hik : i = k
  · subst hik
    rw [if_pos rfl]
    by_cases hi : 0 < (i : ℕ)
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · simp only [Fin.val_mk, show (i : ℕ) - 1 + 1 = i by omega, if_true]
        rw [sqrt_sq_entry _ i.2.le]
      · intro j _ hj
        have : ¬ ((j : ℕ) + 1 = i) := fun h => hj (Fin.ext (by simp only [Fin.val_mk]; omega))
        simp [this]
      · intro h; exact absurd (mem_univ _) h
    · have hi0 : (i : ℕ) = 0 := by omega
      rw [Finset.sum_eq_zero]
      · rw [hi0]; simp
      · intro j _
        have : ¬ ((j : ℕ) + 1 = i) := by omega
        simp [this]
  · rw [if_neg hik]
    apply Finset.sum_eq_zero
    intro j _
    have hik' : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | ring

/-- **su(2): `[S⁺, S⁻] = 2 S^z`.** -/
theorem spin_plus_minus_commutator (d : ℕ) :
    spinPlus d * spinMinus d - spinMinus d * spinPlus d = (2 : ℝ) • spinZ d := by
  ext i k
  rw [Matrix.sub_apply, plus_minus_apply, minus_plus_apply, Matrix.smul_apply, spinZ,
    diagonal_apply, smul_eq_mul]
  by_cases hik : i = k
  · simp only [hik, if_true]; ring
  · simp [hik]

/-- **su(2): `[S^z, S⁺] = S⁺`.** -/
theorem spin_z_plus_commutator (d : ℕ) :
    spinZ d * spinPlus d - spinPlus d * spinZ d = spinPlus d := by
  ext i j
  rw [Matrix.sub_apply, spinZ, diagonal_mul, mul_diagonal]
  simp only [spinPlus]
  by_cases h : (i : ℕ) + 1 = j
  · simp only [h, if_true]
    have hj : (j : ℝ) = (i : ℝ) + 1 := by exact_mod_cast h.symm
    rw [hj]; ring
  · simp [h]

/-- **su(2): `[S^z, S⁻] = -S⁻`.** -/
theorem spin_z_minus_commutator (d : ℕ) :
    spinZ d * spinMinus d - spinMinus d * spinZ d = -spinMinus d := by
  ext i j
  rw [Matrix.sub_apply, spinZ, diagonal_mul, mul_diagonal, Matrix.neg_apply]
  simp only [spinMinus, transpose_apply, spinPlus]
  by_cases h : (j : ℕ) + 1 = i
  · rw [if_pos h]
    have hi : (i : ℝ) = (j : ℝ) + 1 := by exact_mod_cast h.symm
    rw [hi]; ring
  · rw [if_neg h]; ring

/-- **Casimir of the spin-S representation:** `S⁻S⁺ + S^z(S^z + 1) = S(S + 1)`,
`S = (d - 1)/2`. -/
theorem spin_casimir (d : ℕ) :
    spinMinus d * spinPlus d + spinZ d * (spinZ d + 1) =
      ((((d : ℝ) - 1) / 2) * (((d : ℝ) - 1) / 2 + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have hZ1 : spinZ d * (spinZ d + 1) =
      diagonal fun a : Fin d => (((d : ℝ) - 1) / 2 - a) * (((d : ℝ) - 1) / 2 - a + 1) := by
    rw [spinZ, ← diagonal_one, diagonal_add, diagonal_mul_diagonal]
  ext i k
  rw [Matrix.add_apply, minus_plus_apply, hZ1, Matrix.smul_apply, diagonal_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases hik : i = k
  · simp only [hik, if_true]; ring
  · simp [hik]

end Coelestis.CondensedMatter
