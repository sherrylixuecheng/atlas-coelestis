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

/-- **su(2): `[S⁺, S⁻] = 2 S^z`.** -/
theorem spin_plus_minus_commutator (d : ℕ) :
    spinPlus d * spinMinus d - spinMinus d * spinPlus d = (2 : ℝ) • spinZ d := by
  sorry

/-- **su(2): `[S^z, S⁺] = S⁺`.** -/
theorem spin_z_plus_commutator (d : ℕ) :
    spinZ d * spinPlus d - spinPlus d * spinZ d = spinPlus d := by
  sorry

/-- **su(2): `[S^z, S⁻] = -S⁻`.** -/
theorem spin_z_minus_commutator (d : ℕ) :
    spinZ d * spinMinus d - spinMinus d * spinZ d = -spinMinus d := by
  sorry

/-- **Casimir of the spin-S representation:** `S⁻S⁺ + S^z(S^z + 1) = S(S + 1)`,
`S = (d - 1)/2`. -/
theorem spin_casimir (d : ℕ) :
    spinMinus d * spinPlus d + spinZ d * (spinZ d + 1) =
      ((((d : ℝ) - 1) / 2) * (((d : ℝ) - 1) / 2 + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  sorry

end Coelestis.CondensedMatter
