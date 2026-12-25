import Coelestis.CondensedMatter.OneHoleConnectedGroundState
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for `OneHoleConnectedGroundState` (CD-11).

Non-degenerate instance: the symmetric positive hopping matrix `W = [[2, 2], [2, 5]]` on two
configurations has the positive Perron eigenvector `p = (1, 2)` with eigenvalue `k = 6`
(known answer, checked row by row). The graph is connected since every entry is positive.
Witness: the constant ratio `r = 3` satisfies the minimizing identity `heq` (both sides `270`),
so all hypotheses hold together. Consequence: any `r` satisfying `heq` has `r 0 = r 1`. -/

open Coelestis.CondensedMatter
open scoped BigOperators

private def hW : Fin 2 → Fin 2 → ℝ := ![![2, 2], ![2, 5]]

private def hp : Fin 2 → ℝ := ![1, 2]

private lemma hW_symm : ∀ i j, hW i j = hW j i := by
  intro i j; fin_cases i <;> fin_cases j <;> rfl

private lemma hW_nonneg : ∀ i j, 0 ≤ hW i j := by
  intro i j; fin_cases i <;> fin_cases j <;> norm_num [hW]

private lemma hp_pos : ∀ i, 0 < hp i := by
  intro i; fin_cases i <;> norm_num [hp]

/-- Known answer: `W p = 6 p`. -/
private lemma hW_eigen : ∀ i, ∑ j, hW i j * hp j = 6 * hp i := by
  intro i; fin_cases i <;> norm_num [hW, hp, Fin.sum_univ_two]

private lemma hW_connected :
    ∀ i j, Relation.ReflTransGen (fun a b => 0 < hW a b) i j := by
  intro i j
  exact Relation.ReflTransGen.single (by fin_cases i <;> fin_cases j <;> norm_num [hW])

/-- Witness: the constant ratio `r = 3` satisfies the minimizing identity, and the theorem
returns that constant. -/
example : ∃ c : ℝ, ∀ i, (fun _ : Fin 2 => (3 : ℝ)) i = c :=
  oneHole_connected_ground_state_unique hW hp 6 hW_symm hW_nonneg hp_pos hW_eigen
    hW_connected (fun _ => 3) (by norm_num [hW, hp, Fin.sum_univ_two])

/-- Consequence: every ratio satisfying the minimizing identity is constant. -/
example (r : Fin 2 → ℝ)
    (heq : 6 * (∑ i, (hp i * r i) ^ 2) = ∑ i, ∑ j, hW i j * (hp i * r i) * (hp j * r j)) :
    r 0 = r 1 := by
  obtain ⟨c, hc⟩ := oneHole_connected_ground_state_unique hW hp 6 hW_symm hW_nonneg hp_pos
    hW_eigen hW_connected r heq
  exact (hc 0).trans (hc 1).symm
