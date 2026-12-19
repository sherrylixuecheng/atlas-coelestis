import Coelestis.AdvancedQuantum.CompactSupportRegularSolution

/-!
# Tests for QA-07 · regular solution and Jost function on `[0, R]`

A witness that the hypotheses (continuity on `[0, R]`, `0 ≤ R`, reality) hold together for the
zero potential on `[0, 1]`, and known answers: at `k = 0` and `V = 0` the regular solution is
`φ(0, r) = r`, `φ'(0, r) = 1` on `[0, 1]`, so the Jost function at threshold is `F(0) = -1`.
-/

set_option autoImplicit false

open Set Complex

namespace Coelestis.AdvancedQuantum.CompactSupportRegularSolutionTest

open Coelestis.AdvancedQuantum

/-- The zero potential on `[0, 1]` satisfies every hypothesis used above. -/
theorem zero_potential_witness :
    (0 : ℝ) ≤ 1 ∧ ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ((fun _ : ℝ => (0 : ℂ)) r).im = 0 :=
  ⟨zero_le_one, continuousOn_const, fun _ _ => rfl⟩

/-- Known answer: for `V = 0` and `k = 0` the regular solution is `r` with slope `1`. -/
theorem zero_potential_threshold (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    regularSolution 1 (fun _ => 0) 0 r = r ∧ regularSolutionDeriv 1 (fun _ => 0) 0 r = 1 := by
  have h := regularSolution_unique 1 (fun _ => 0) zero_le_one continuousOn_const 0
    (fun r => (r : ℂ)) (fun _ => 1) (by simp) rfl
    (fun r _ => ((hasDerivAt_id r).ofReal_comp).hasDerivWithinAt.congr_deriv (by simp))
    (fun r _ => (hasDerivAt_const r (1 : ℂ)).hasDerivWithinAt.congr_deriv (by simp))
    r hr
  exact ⟨h.1.symm, h.2.symm⟩

/-- Known answer: the threshold Jost function of the zero potential on `[0, 1]` is `-1`. -/
theorem zero_potential_jost_threshold : jostFunction 1 (fun _ => 0) 0 = -1 := by
  obtain ⟨h1, h2⟩ := zero_potential_threshold 1 ⟨zero_le_one, le_rfl⟩
  simp [jostFunction, h1, h2]

/-- The real-potential nonvanishing theorem applies to the zero potential at `k = 1`. -/
theorem zero_potential_jost_one_ne_zero : jostFunction 1 (fun _ => 0) (1 : ℝ) ≠ 0 :=
  jostFunction_ne_zero_of_real 1 (fun _ => 0) zero_le_one continuousOn_const
    (fun _ _ => rfl) 1 one_pos

end Coelestis.AdvancedQuantum.CompactSupportRegularSolutionTest
