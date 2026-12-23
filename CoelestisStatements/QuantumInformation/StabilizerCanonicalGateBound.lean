import CoelestisStatements.QuantumInformation.GottesmanKnill
import Mathlib

set_option autoImplicit false
namespace Coelestis.QuantumInformation

abbrev XBits (n : ℕ) := Fin n → Bool
abbrev ZBits (n : ℕ) := Fin n → Bool
structure BinaryXZRow (n : ℕ) where
  x : XBits n
  z : ZBits n
def xSupport {n : ℕ} (r : BinaryXZRow n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => r.x j)
structure CanonicalRankPlan (n : ℕ) where
  stages : Fin (n + 1) → BinaryXZRow n
  rank : Fin (n + 1) → ℕ
  rank_zero : rank 0 = (xSupport (stages 0)).card
  rank_step : ∀ i : Fin n, rank i.succ = rank i.castSucc + 1
  rank_bound : ∀ i, rank i ≤ n
  gates : Fin n → List (GkGate n)
  gate_step : ∀ i : Fin n, (gates i).length ≤ 5 * n

def CanonicalRankPlan.circuit {n : ℕ} (P : CanonicalRankPlan n) : List (GkGate n) :=
  (List.finRange n).flatMap P.gates

theorem CanonicalRankPlan.circuit_length_eq_sum {n : ℕ} (P : CanonicalRankPlan n) :
    P.circuit.length = ∑ i : Fin n, (P.gates i).length := by
  sorry

theorem CanonicalRankPlan.circuit_length_le {n : ℕ} (P : CanonicalRankPlan n) :
    P.circuit.length ≤ n * (5 * n) := by
  sorry

end Coelestis.QuantumInformation
