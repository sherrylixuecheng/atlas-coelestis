import Coelestis.ChemicalGraph.SpectralMoments
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for CG-14 · Spectral moments count closed walks

1. **The hypotheses can hold together** (the statements are not vacuous): the Hermitian hypothesis
   of CG-14.6 holds for every simple graph, here for the cyclopropenyl ring `K_3`.
2. **Known answers**, computed directly from the matrix and compared with the counting side:
   * cyclopropenyl `K_3`: `tr A^2 = 6 = 2 · 3` bonds, `tr A^3 = 6 = 6 · 1` triangle, `tr A = 0`;
   * butadiene skeleton `P_4`: `tr A^2 = 6 = 2 · 3` bonds, no triangles, `tr A^3 = 0`;
   * walks in `K_3`: `(A^2)_00 = 2` walks `0 → 1 → 0`, `0 → 2 → 0`, and `(A^2)_01 = 1` (`0 → 2 → 1`).
-/

namespace Coelestis.ChemicalGraph.Test

open SimpleGraph Matrix Finset

/-- Test 1: the Hermitian hypothesis of CG-14.6 holds (for every simple graph, here `K_3`). -/
example : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (⊤ : SimpleGraph (Fin 3)).transpose_adjMatrix

example (hHerm : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℝ).IsHermitian) :
    ∑ i, hHerm.eigenvalues i ^ 3 = 6 := by
  rw [← trace_adjMatrix_pow_eq_sum_eigenvalues_pow, trace_adjMatrix_cube]
  have hTri : #((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3) = 1 := by decide
  simp [hTri]

/-- Test 2a: `K_3` has one triangle and three bonds. -/
example : #((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3) = 1 := by decide

example : #(⊤ : SimpleGraph (Fin 3)).edgeFinset = 3 := by decide

/-- Test 2b: direct computation `tr A^3 = 6` and `tr A^2 = 6` for `K_3` agrees with CG-14.5/14.4. -/
example : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℕ ^ 3).trace = 6 := by decide

example : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℕ ^ 3).trace =
    6 * #((⊤ : SimpleGraph (Fin 3)).cliqueFinset 3) := by decide

example : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℕ ^ 2).trace =
    2 * #(⊤ : SimpleGraph (Fin 3)).edgeFinset := by decide

example : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℤ).trace = 0 := trace_adjMatrix_eq_zero _

/-- Test 2c: butadiene skeleton `P_4`: three bonds, no triangle. -/
example : ((pathGraph 4).adjMatrix ℕ ^ 2).trace = 6 := by decide

example : ((pathGraph 4).adjMatrix ℕ ^ 3).trace = 0 := by decide

example : ((pathGraph 4).adjMatrix ℤ ^ 3).trace = 0 := by
  rw [trace_adjMatrix_cube]
  have hTri : #((pathGraph 4).cliqueFinset 3) = 0 := by decide
  simp [hTri]

/-- Test 2d: walk counts in `K_3` from CG-14.1. -/
example : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℕ ^ 2) 0 0 = 2 := by decide

example : Fintype.card {p : (⊤ : SimpleGraph (Fin 3)).Walk 0 1 | p.length = 2} = 1 := by
  have hWalk := adjMatrix_pow_apply_eq_card_walk_length (α := ℕ) (⊤ : SimpleGraph (Fin 3)) 2 0 1
  have hEntry : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℕ ^ 2) 0 1 = 1 := by decide
  rw [hEntry, Nat.cast_id] at hWalk
  exact hWalk.symm

/-- Test 2e: closed walks of length 3 in `K_3`: 6 (3 start vertices times 2 directions). -/
example : Fintype.card (Σ u : Fin 3, {p : (⊤ : SimpleGraph (Fin 3)).Walk u u | p.length = 3})
    = 6 := by
  have h := trace_adjMatrix_pow_eq_card_closedWalk (α := ℕ) (⊤ : SimpleGraph (Fin 3)) 3
  have hTr : ((⊤ : SimpleGraph (Fin 3)).adjMatrix ℕ ^ 3).trace = 6 := by decide
  rw [hTr, Nat.cast_id] at h
  exact h.symm

end Coelestis.ChemicalGraph.Test
