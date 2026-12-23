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

private noncomputable def A2 : Matrix Unit Unit ℝ := fun _ _ ↦ 5 / 4
private noncomputable def B2 : Matrix Unit Unit ℝ := fun _ _ ↦ 3 / 4
private def mode : Unit ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 3) (fun _ ↦ -1)

/-- Non-zero coupling `B = 3/4`, `A = 5/4`: the RPA frequency is `√(A² − B²) = 1` with mode
`(X, Y) = (3, −1)`. Known answer: the partner `(−1, 3)` is an eigenvector at `−1`. -/
example : rpaMatrix A2 B2 *ᵥ casidaExchange mode = (-1 : ℝ) • casidaExchange mode := by
  apply (casida_negative_partner A2 B2 (v := mode) (ω := 1) ?_ ?_).2.1
  · intro hz
    have := congrFun hz (Sum.inl ())
    norm_num [mode] at this
  · funext i
    cases i <;> norm_num [rpaMatrix, A2, B2, mode, mulVec, dotProduct, Fintype.sum_sum_type]

end CoelestisTest.ExcitedStates
