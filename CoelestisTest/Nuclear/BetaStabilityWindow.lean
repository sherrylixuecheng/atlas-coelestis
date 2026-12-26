import Coelestis.Nuclear.BetaStabilityWindow

/-!
Tests for `Coelestis.Nuclear.BetaStabilityWindow` (catalogue id NR-04).
Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Nuclear.Test

open Coelestis.Nuclear

/-- Known answer: offset `1/4`, no pairing, inside the window; offset `3/4` outside. -/
example : (0 ≤ (1 : ℝ) * (1 + 2 * (1 / 4)) + 0 ∧ 0 ≤ (1 : ℝ) * (1 - 2 * (1 / 4)) + 0) := by
  refine (neighbour_inequalities_iff one_pos).mpr ?_
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num

example : ¬ (0 ≤ (1 : ℝ) * (1 + 2 * (3 / 4)) + 0 ∧ 0 ≤ (1 : ℝ) * (1 - 2 * (3 / 4)) + 0) := by
  intro h
  linarith [h.2]

/-- Pairing signs around the odd-odd nuclide `(1, 1)`. -/
example : liquidDropMassPairing 2 0 = -1 ∧ liquidDropMassPairing 0 2 = -1 := by
  have h := pairing_of_neighbours 0 0
  norm_num [liquidDropMassPairing] at h ⊢

/-- Non-vacuity: a stable odd-mass nuclide. The coefficients put the parabola's vertex at the
middle charge `Z = 1` of the isobar `A = 3`. -/
example (aV aS aP : ℝ) :
    IsobarBetaStable aV aS 1 1 aP 0
      (2 * (1 * (3 : ℝ) ^ (-(1 / 3 : ℝ)) + 4 * 1 / 3) - 4) 0 1 := by
  refine (isobar_beta_stable_iff aV aS 1 1 aP 0 _ one_pos one_pos 0 1).mpr ?_
  have hCast : ((0 + 1 + (1 + 1) : ℕ) : ℝ) = 3 := by norm_num
  have hDen : (0 : ℝ) < 1 * (3 : ℝ) ^ (-(1 / 3 : ℝ)) + 4 * 1 / 3 := by positivity
  have hVertex : ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability.betaStableZ 3 1 1 0
      (2 * (1 * (3 : ℝ) ^ (-(1 / 3 : ℝ)) + 4 * 1 / 3) - 4) = 1 := by
    unfold ChemPaperLib.NuclearAndRadiochemistry.IsotopeAndStability.betaStableZ
    rw [div_eq_one_iff_eq (by linarith)]
    ring
  have hPairing : liquidDropMassPairing (0 + 1) (1 + 1) = 0 := by
    norm_num [liquidDropMassPairing]
  rw [hCast, hVertex, hPairing]
  norm_num

end Coelestis.Nuclear.Test
