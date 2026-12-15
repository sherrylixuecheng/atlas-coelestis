import Coelestis.ChemicalGraph.KekuleCount
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Tests for CG-06 · Kekulé count from the adjacency determinant

1. **The hypotheses can hold together** (the main theorem is not vacuous): the path graphs
   (ethylene `P₂`, butadiene `P₄`) are alternant and acyclic, so the ring condition holds; benzene
   `C₆` is alternant and its only ring size, 6, is not divisible by four (a 4-cycle in `C₆` is
   excluded by a finite check, and longer cycles do not fit in 6 atoms).
2. **Known answers.** The determinants are computed directly from the matrices: ethylene
   `det A = -1`, butadiene `det A = 1`, benzene `det A = -4`, cyclobutadiene `det A = 0`. The theorem
   then gives `K(P₂) = 1`, `K(P₄) = 1`, `K(C₆) = 2` (the two Kekulé structures of benzene).
   For cyclobutadiene `C₄` the edge permutations are counted directly (4 of them), so CG-06.3 gives
   `K(C₄) = 2`, while `det A = 0 ≠ (-1)² · 2²`: the ring condition of the main theorem cannot be
   dropped, and CG-06.6's bound `|det A| ≤ K²` is strict there.
-/

namespace Coelestis.ChemicalGraph.KekuleCountTest

open SimpleGraph Equiv Coelestis.ChemicalGraph

/-- The ring condition holds for every acyclic graph. -/
lemma ringCondition_of_isAcyclic {V : Type*} {G : SimpleGraph V} (h : G.IsAcyclic) :
    ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length :=
  fun _ p hp => absurd hp (h p)

/-- Test 1a: the ring condition holds for benzene `C₆`. -/
lemma ringCondition_benzene :
    ∀ (v : Fin 6) (p : (cycleGraph 6).Walk v v), p.IsCycle → ¬ 4 ∣ p.length := by
  intro v p hp h4
  have hle : p.length ≤ 6 := by
    have := hp.support_nodup.length_le_card
    simpa [Walk.length_support] using this
  have h3 := hp.three_le_length
  have hlen : p.length = 4 := by omega
  have key : ∀ v b c d : Fin 6, (cycleGraph 6).Adj v b → (cycleGraph 6).Adj b c →
      (cycleGraph 6).Adj c d → (cycleGraph 6).Adj d v → [b, c, d, v].Nodup → False := by
    decide
  match p, hp, hlen with
  | .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil))), hp, _ =>
    exact key _ _ _ _ h1 h2 h3 h4 (by simpa using hp.support_nodup)

/-- Test 2a: ethylene `P₂` has `det A = -1`, computed directly. -/
lemma det_ethylene : ((pathGraph 2).adjMatrix ℤ).det = -1 := by
  rw [Matrix.det_fin_two]
  decide

/-- Test 2b: butadiene `P₄` has `det A = 1`, computed directly. -/
lemma det_butadiene : ((pathGraph 4).adjMatrix ℤ).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Matrix.submatrix]
  decide

/-- Test 2c: benzene `C₆` has `det A = -4`, computed directly. -/
lemma det_benzene : ((cycleGraph 6).adjMatrix ℤ).det = -4 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, cycleGraph_adj, Matrix.submatrix]
  decide

/-- Test 2d: cyclobutadiene `C₄` has `det A = 0`, computed directly. -/
lemma det_cyclobutadiene : ((cycleGraph 4).adjMatrix ℤ).det = 0 := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, cycleGraph_adj, Matrix.submatrix]
  decide

/-- Test 2e: ethylene has exactly one Kekulé structure (from the main theorem and `det A = -1`). -/
example : kekuleCount (pathGraph 2) = 1 := by
  have h := dewar_longuetHiggins (pathGraph 2) (IsBipartite.pathGraph 2)
    (ringCondition_of_isAcyclic (isAcyclic_pathGraph 2))
  rw [det_ethylene] at h
  have hz : ((kekuleCount (pathGraph 2) : ℤ)) ^ 2 = 1 ^ 2 := by simp at h; linarith
  have h' : kekuleCount (pathGraph 2) ^ 2 = 1 ^ 2 := by exact_mod_cast hz
  exact Nat.pow_left_injective two_ne_zero h'

/-- Test 2f: butadiene has exactly one Kekulé structure. -/
example : kekuleCount (pathGraph 4) = 1 := by
  have h := dewar_longuetHiggins (pathGraph 4) (IsBipartite.pathGraph 4)
    (ringCondition_of_isAcyclic (isAcyclic_pathGraph 4))
  rw [det_butadiene] at h
  have hz : ((kekuleCount (pathGraph 4) : ℤ)) ^ 2 = 1 ^ 2 := by simp at h; linarith
  have h' : kekuleCount (pathGraph 4) ^ 2 = 1 ^ 2 := by exact_mod_cast hz
  exact Nat.pow_left_injective two_ne_zero h'

/-- Test 2g: benzene has exactly two Kekulé structures (`det A = (-1)³ · 2² = -4`). -/
example : kekuleCount (cycleGraph 6) = 2 := by
  have h := dewar_longuetHiggins (cycleGraph 6) (IsBipartite.cycleGraph_of_even (by decide))
    ringCondition_benzene
  rw [det_benzene] at h
  have hz : ((kekuleCount (cycleGraph 6) : ℤ)) ^ 2 = 2 ^ 2 := by simp at h; linarith
  have h' : kekuleCount (cycleGraph 6) ^ 2 = 2 ^ 2 := by exact_mod_cast hz
  exact Nat.pow_left_injective two_ne_zero h'

/-- Test 2h: cyclobutadiene has four edge permutations, hence `K(C₄) = 2` by CG-06.3 … -/
lemma kekuleCount_cyclobutadiene : kekuleCount (cycleGraph 4) = 2 := by
  have h := card_adjPerms_eq_kekuleCount_sq (cycleGraph 4)
    (IsBipartite.cycleGraph_of_even (by decide))
  have hc : (Finset.univ.filter
      (fun σ : Perm (Fin 4) => ∀ i, (cycleGraph 4).Adj (σ i) i)).card = 4 := by
    decide
  have h' : kekuleCount (cycleGraph 4) ^ 2 = 2 ^ 2 := by
    rw [← h]; convert hc
  exact Nat.pow_left_injective two_ne_zero h'

/-- … while `det A = 0`: the main formula fails without the ring condition, and the bound
`|det A| ≤ K²` of CG-06.6 is strict. -/
example : ((cycleGraph 4).adjMatrix ℤ).det ≠
    (-1) ^ (Fintype.card (Fin 4) / 2) * (kekuleCount (cycleGraph 4) : ℤ) ^ 2 := by
  rw [det_cyclobutadiene, kekuleCount_cyclobutadiene]
  decide

end Coelestis.ChemicalGraph.KekuleCountTest
