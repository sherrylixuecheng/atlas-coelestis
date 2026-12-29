import Coelestis.PhaseTransformations.BraggWilliamsGlobalMin

/-!
# Tests for the Bragg–Williams global minimum (PT-05)

* Known answers: the disordered free energy `f(0) = −kT log 2` and the fully ordered value
  `f(1) = −kT_c/2` (with `0 · log 0 = 0`).
* Non-vacuity: `k = 1`, `T = 1`, `T_c = 2` satisfy `0 < k`, `0 < T < T_c`, and the theorem then
  gives an ordered minimizer strictly below the disordered free energy.
-/

namespace Coelestis.PhaseTransformations.Test

open Coelestis.PhaseTransformations Real Set

/-- Known answer: `f(0) = −kT log 2`. -/
example (k Tc T : ℝ) : braggWilliamsFreeEnergy k Tc T 0 = -(k * T * Real.log 2) := by
  simp only [braggWilliamsFreeEnergy]
  rw [show ((1 : ℝ) + 0) / 2 = 2⁻¹ by norm_num, show ((1 : ℝ) - 0) / 2 = 2⁻¹ by norm_num,
    Real.log_inv]
  ring

/-- Known answer: `f(1) = −kT_c/2`. -/
example (k Tc T : ℝ) : braggWilliamsFreeEnergy k Tc T 1 = -(k * Tc / 2) := by
  simp only [braggWilliamsFreeEnergy]
  norm_num

/-- Non-vacuity witness: at `k = T = 1`, `T_c = 2` there is an ordered minimizer below `f(0)`. -/
example : ∃ η ∈ Ioo (0 : ℝ) 1, braggWilliamsFreeEnergy 1 2 1 η < braggWilliamsFreeEnergy 1 2 1 0 := by
  obtain ⟨η, hη, -, -, hlt⟩ := braggWilliams_ordered_global_min (k := 1) (Tc := 2) (T := 1)
    one_pos one_pos (by norm_num)
  exact ⟨η, hη, hlt⟩

end Coelestis.PhaseTransformations.Test
