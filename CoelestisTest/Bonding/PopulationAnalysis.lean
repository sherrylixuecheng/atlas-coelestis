import Coelestis.Bonding.PopulationAnalysis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tests for CB-12 · Mulliken and Löwdin population analysis

Minimal-basis H₂: two normalized real 1s orbitals, one on each atom, with overlap `s = 1/2`, so
`S = [[1, 1/2], [1/2, 1]] = ½·1 + ½·J` with `J` the all-ones matrix.

1. **The hypotheses can hold together**: `S` is positive definite and the closed-shell bonding
   density matrix `P = 2 c cᵀ` with `c = (1, 1)/√(2(1+s))`, i.e. `P = (2/3)·J`, is positive
   semidefinite with `tr(P S) = 2`.
2. **Known answer**: for this `P` each hydrogen atom has Mulliken gross population `1`; the Löwdin
   populations then also sum to `2` and are nonnegative.
3. **Mulliken populations can be negative**: for the positive semidefinite `P = c cᵀ` with
   `c = (1, -3)`, the Mulliken population of orbital `0` is `-1/2`, whereas every Löwdin orbital
   population is nonnegative for the positive-definite overlap matrix `S` (CB-12.4).
4. **Orthonormal basis**: with `S = 1` both orbital populations are the diagonal entries of `P`.
-/

namespace Coelestis.Bonding.Test

open Matrix

private def ones : Fin 2 → ℝ := ![1, 1]

/-- The all-ones matrix `J = 1 1ᵀ`. -/
private def J : Matrix (Fin 2) (Fin 2) ℝ := vecMulVec ones (star ones)

/-- Overlap matrix of two normalized orbitals with overlap `1/2`. -/
private noncomputable def S : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 2 : ℝ) • J

/-- Closed-shell bonding-orbital density matrix of minimal-basis H₂ at `s = 1/2`. -/
private noncomputable def P : Matrix (Fin 2) (Fin 2) ℝ := (2 / 3 : ℝ) • J

private theorem S_posDef : S.PosDef :=
  (PosDef.one.smul (by norm_num)).add_posSemidef
    ((posSemidef_vecMulVec_self_star ones).smul (by norm_num))

private theorem P_posSemidef : P.PosSemidef :=
  (posSemidef_vecMulVec_self_star ones).smul (by norm_num)

private theorem S_apply (i j : Fin 2) : S i j = if i = j then 1 else 1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [S, J, ones, vecMulVec_apply]

private theorem P_apply (i j : Fin 2) : P i j = 2 / 3 := by
  simp [P, J, ones]
  fin_cases i <;> fin_cases j <;> simp

private theorem trace_PS : (P * S).trace = (2 : ℕ) := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_two, S_apply, P_apply]
  norm_num

/-- Test 1: the hypotheses of `populations_sum_eq_electronNumber` and `loewdin_nonneg` hold
together. -/
example : S.PosDef ∧ P.PosSemidef ∧ (P * S).trace = (2 : ℕ) :=
  ⟨S_posDef, P_posSemidef, trace_PS⟩

/-- Test 2a: each H atom carries Mulliken gross population `1`. -/
example (a : Fin 2) : mullikenGross id P S a = 1 := by
  have hfilter : (Finset.univ.filter fun μ : Fin 2 => id μ = a) = {a} := by
    ext μ; simp
  rw [mullikenGross, hfilter, Finset.sum_singleton, mullikenOrbital, Matrix.mul_apply,
    Fin.sum_univ_two]
  fin_cases a <;> norm_num [S_apply, P_apply]

/-- Test 2b: the Löwdin gross populations sum to two electrons and are nonnegative. -/
example : ∑ a, loewdinGross id P S a = (2 : ℕ) ∧ ∀ a, 0 ≤ loewdinGross id P S a :=
  ⟨(populations_sum_eq_electronNumber id P S 2 S_posDef trace_PS).2,
    (loewdin_nonneg id P S S_posDef P_posSemidef).2⟩

private def c : Fin 2 → ℝ := ![1, -3]

/-- Test 3: a negative Mulliken orbital population for a positive semidefinite `P`, while the
Löwdin orbital populations of the same `P` are nonnegative. -/
example : (vecMulVec c (star c)).PosSemidef ∧ mullikenOrbital (vecMulVec c (star c)) S 0 = -1 / 2 ∧
    ∀ μ, 0 ≤ loewdinOrbital (vecMulVec c (star c)) S μ := by
  refine ⟨posSemidef_vecMulVec_self_star c, ?_,
    (loewdin_nonneg id (vecMulVec c (star c)) S S_posDef
      (posSemidef_vecMulVec_self_star c)).1⟩
  rw [mullikenOrbital, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num [S_apply, c, vecMulVec_apply]

/-- Test 4: in an orthonormal basis both orbital populations are the diagonal of `P`. -/
example (μ : Fin 2) : mullikenOrbital P 1 μ = P μ μ ∧ loewdinOrbital P 1 μ = P μ μ := by
  refine ⟨by simp [mullikenOrbital], ?_⟩
  rw [← (mulliken_eq_loewdin_of_orthonormal id P).1]
  simp [mullikenOrbital]

end Coelestis.Bonding.Test
