import Coelestis.QuantumInformation.StabilizerCanonicalRankTermination
import Coelestis.QuantumInformation.StabilizerPivotColumnLoop
import Coelestis.QuantumInformation.GottesmanKnill

/-!
# QI-125 · Canonical-form synthesis

This module follows the canonical-form route of Aaronson--Gottesman.  A
successful rank step is represented by a Clifford circuit together with the
column-clearing invariant.  The finite rank loop is then concatenated into a
single canonical-form circuit.  The construction is conditional on the
explicit row-operation witnesses, which are the data produced by a tableau
elimination algorithm.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation

structure CanonicalRankPlan (n : ℕ) where
  stages : Fin (n + 1) → BinaryXZRow n
  rank : Fin (n + 1) → ℕ
  rank_zero : rank 0 = (xSupport (stages 0)).card
  rank_step : ∀ i : Fin n,
    rank i.succ = rank i.castSucc + 1
  rank_bound : ∀ i, rank i ≤ n
  gates : Fin n → List (GkGate n)
  gate_step : ∀ i : Fin n,
    (gates i).length ≤ 5 * n

/-- The final stage of a successful canonical rank plan has full X rank. -/
theorem CanonicalRankPlan.final_full_rank {n : ℕ} (P : CanonicalRankPlan n) :
    P.rank ⟨n - P.rank 0, by omega⟩ = n := by
  have h0 := P.rank_zero
  have hcard : (xSupport (P.stages 0)).card ≤ n := by
    simpa [xSupport] using Finset.card_le_univ (s := xSupport (P.stages 0))
  have hrank0 : P.rank 0 ≤ n := P.rank_bound 0
  let r : ℕ → ℕ := fun i => P.rank ⟨min i n, by omega⟩
  have hstep : ∀ i : ℕ, i < n - P.rank 0 →
      r (i + 1) = r i + 1 := by
    intro i hi
    have hi' : i < n := lt_of_lt_of_le hi (Nat.sub_le _ _)
    have hi1 : i + 1 ≤ n := by omega
    simpa [r, min_eq_left (Nat.le_of_lt hi'), min_eq_left hi1] using P.rank_step ⟨i, hi'⟩
  have hbound : ∀ i : ℕ, r i ≤ n := by
    intro i
    exact P.rank_bound ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _ )⟩
  have h := rank_loop_reaches_full (n := n) (k := P.rank 0)
    (by omega) r (by simp [r]) hstep hbound
  simpa [r, min_eq_left (Nat.sub_le n (P.rank 0))] using h

/-- Concatenate all successful rank-step circuits into one finite circuit. -/
def CanonicalRankPlan.circuit {n : ℕ} (P : CanonicalRankPlan n) : List (GkGate n) :=
  (List.finRange n).flatMap P.gates

/-- The flat-map circuit length is the sum of the stage lengths. -/
theorem CanonicalRankPlan.circuit_length_eq_sum {n : ℕ} (P : CanonicalRankPlan n) :
    P.circuit.length = ∑ i : Fin n, (P.gates i).length := by
  simp [CanonicalRankPlan.circuit, List.length_flatMap,
    ← List.sum_toFinset _ (List.nodup_finRange n)]

end Coelestis.QuantumInformation
