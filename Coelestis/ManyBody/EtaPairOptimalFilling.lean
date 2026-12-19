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
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold etaPairOccupation
  field_simp
  ring

/-- For odd L=2k+1 the largest exhibited pair-mode occupation across
integer fillings is uniquely attained at m=k+1. -/
theorem eta_pair_optimal_filling (k : ℕ) (m : ℕ) :
    etaPairOccupation (2 * k + 1) m ≤ etaPairOccupation (2 * k + 1) (k + 1) ∧
    (etaPairOccupation (2 * k + 1) m = etaPairOccupation (2 * k + 1) (k + 1) ↔ m = k + 1) := by
  have hL : 0 < 2 * k + 1 := by omega
  have hLr : 0 < ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast hL
  have hM := eta_pair_occupation_deficit hL m
  have hK := eta_pair_occupation_deficit hL (k + 1)
  have hHalf : (((2 * k + 1 : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 := by push_cast; ring
  rw [hHalf] at hM hK
  have hCast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := Nat.cast_succ k
  rw [hCast, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div] at hK
  have hExact := (sub_eq_zero.mp hK).symm
  rw [hExact]
  constructor
  · apply sub_nonneg.mp
    rw [hM]
    exact div_nonneg (sq_nonneg _) hLr.le
  · constructor
    · intro hEq
      rw [hEq, sub_self] at hM
      have hSq : ((m : ℝ) - ((k : ℝ) + 1)) ^ 2 = 0 :=
        (div_eq_zero_iff.mp hM.symm).resolve_right hLr.ne'
      have hSub := sub_eq_zero.mp (sq_eq_zero_iff.mp hSq)
      exact_mod_cast hSub
    · rintro rfl
      exact hExact

end Coelestis.ManyBody
