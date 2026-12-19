import Coelestis.ExcitedStates.CasidaPartners
import Mathlib.Tactic.NormNum

/-! # A single forward amplitude at frequency two has a backward partner. -/
namespace CoelestisTest.ExcitedStates

open Coelestis.ExcitedStates Matrix QM.ManyBody

private def forward : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
private def A : Matrix Unit Unit ℝ := fun _ _ ↦ 2

example : rpaMatrix A 0 *ᵥ casidaExchange forward = (-2 : ℝ) • casidaExchange forward := by
  apply (casida_negative_partner A 0 (v := forward) (ω := 2) ?_ ?_).2.1
  · intro hz
    have := congrFun hz (Sum.inl ())
    norm_num [forward] at this
  · funext i
    cases i <;> norm_num [rpaMatrix, A, forward, mulVec, dotProduct, Fintype.sum_sum_type]

end CoelestisTest.ExcitedStates
