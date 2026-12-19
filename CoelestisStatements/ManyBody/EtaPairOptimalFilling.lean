import QM.ManyBody.EtaPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# MB-27 · Optimal filling of the exhibited Yang η-pair mode

The mapped exact eigenvalue of the on-site pair block is
m(L−m+1)/L. Completing its square quantifies the finite-size penalty
for moving away from the optimal filling. At odd L the optimal
filling is an allowed integer and uniquely maximizes this eigenvalue
among the η-pair states on L sites. The result compares occupations
between states; it does not order other eigenvalues within one state.
-/
namespace Coelestis.ManyBody

open QM.ManyBody

/-- Exact finite-size deficit of the staggered pair-mode occupation. -/
theorem eta_pair_occupation_deficit {L : ℕ} (hL : 0 < L) (m : ℕ) :
    ((L : ℝ) + 1) ^ 2 / (4 * L) - etaPairOccupation L m =
      ((m : ℝ) - ((L : ℝ) + 1) / 2) ^ 2 / L := by
  sorry

/-- For odd L=2k+1 the largest exhibited pair-mode occupation across
integer fillings is uniquely attained at m=k+1. -/
theorem eta_pair_optimal_filling (k : ℕ) (m : ℕ) :
    etaPairOccupation (2 * k + 1) m ≤ etaPairOccupation (2 * k + 1) (k + 1) ∧
    (etaPairOccupation (2 * k + 1) m = etaPairOccupation (2 * k + 1) (k + 1) ↔ m = k + 1) := by
  sorry

end Coelestis.ManyBody
