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
private theorem zero_potential_witness :
    (0 : ℝ) ≤ 1 ∧ ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc 0 1) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ((fun _ : ℝ => (0 : ℂ)) r).im = 0 :=
  ⟨zero_le_one, continuousOn_const, fun _ _ => rfl⟩

/-- Known answer: for `V = 0` and `k = 0` the regular solution is `r` with slope `1`. -/
private theorem zero_potential_threshold (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    regularSolution 1 (fun _ => 0) 0 r = r ∧ regularSolutionDeriv 1 (fun _ => 0) 0 r = 1 := by
  have h := regularSolution_unique 1 (fun _ => 0) zero_le_one continuousOn_const 0
    (fun r => (r : ℂ)) (fun _ => 1) (by simp) rfl
    (fun r _ => ((hasDerivAt_id r).ofReal_comp).hasDerivWithinAt.congr_deriv (by simp))
    (fun r _ => (hasDerivAt_const r (1 : ℂ)).hasDerivWithinAt.congr_deriv (by simp))
    r hr
  exact ⟨h.1.symm, h.2.symm⟩

/-- Known answer: the threshold Jost function of the zero potential on `[0, 1]` is `-1`. -/
private theorem zero_potential_jost_threshold : jostFunction 1 (fun _ => 0) 0 = -1 := by
  obtain ⟨h1, h2⟩ := zero_potential_threshold 1 ⟨zero_le_one, le_rfl⟩
  simp [jostFunction, h1, h2]

/-- The real-potential nonvanishing theorem applies to the zero potential at `k = 1`. -/
private theorem zero_potential_jost_one_ne_zero : jostFunction 1 (fun _ => 0) (1 : ℝ) ≠ 0 :=
  jostFunction_ne_zero_of_real 1 (fun _ => 0) zero_le_one continuousOn_const
    (fun _ _ => rfl) 1 one_pos

/-- Square well `V = -3` on `[0, 1]` at `k = 1`: the equation `φ'' = (V - k²) φ = -4 φ`
has regular solution `φ(r) = sin(2r)/2`, `φ'(r) = cos(2r)`. -/
private theorem square_well_solution (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
    regularSolution 1 (fun _ => -3) 1 r = ((Real.sin (2 * r) / 2 : ℝ) : ℂ) ∧
      regularSolutionDeriv 1 (fun _ => -3) 1 r = ((Real.cos (2 * r) : ℝ) : ℂ) := by
  have hu (s : ℝ) : HasDerivAt (fun s : ℝ => ((Real.sin (2 * s) / 2 : ℝ) : ℂ))
      ((Real.cos (2 * s) : ℝ) : ℂ) s := by
    have h := (((Real.hasDerivAt_sin (2 * s)).comp s
      ((hasDerivAt_id s).const_mul 2)).div_const 2).ofReal_comp
    refine h.congr_deriv ?_
    push_cast
    ring
  have hdu (s : ℝ) : HasDerivAt (fun s : ℝ => ((Real.cos (2 * s) : ℝ) : ℂ))
      ((-3 - 1 ^ 2) * ((Real.sin (2 * s) / 2 : ℝ) : ℂ)) s := by
    have h := ((Real.hasDerivAt_cos (2 * s)).comp s
      ((hasDerivAt_id s).const_mul 2)).ofReal_comp
    refine h.congr_deriv ?_
    push_cast
    ring
  have h := regularSolution_unique 1 (fun _ => -3) zero_le_one continuousOn_const 1
    (fun s => ((Real.sin (2 * s) / 2 : ℝ) : ℂ)) (fun s => ((Real.cos (2 * s) : ℝ) : ℂ))
    (by simp) (by simp)
    (fun s _ => (hu s).hasDerivWithinAt) (fun s _ => (hdu s).hasDerivWithinAt) r hr
  exact ⟨h.1.symm, h.2.symm⟩

/-- Known answer: at `r = π/4 ∈ [0, 1]` the square-well regular solution is `1/2`
and its slope is `0`. -/
example : regularSolution 1 (fun _ => -3) 1 (Real.pi / 4) = 1 / 2 ∧
    regularSolutionDeriv 1 (fun _ => -3) 1 (Real.pi / 4) = 0 := by
  have hmem : Real.pi / 4 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by linarith [Real.pi_lt_four]⟩
  obtain ⟨h1, h2⟩ := square_well_solution (Real.pi / 4) hmem
  have h2π : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [h1, h2, h2π, Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

/-- The square-well Jost function at `k = 1` equals `e^{i}(i·sin 2/2 - cos 2)` and,
by the real-potential theorem, does not vanish. -/
example : jostFunction 1 (fun _ => -3) 1 =
      exp I * (((Real.sin 2 / 2 : ℝ) : ℂ) * I - ((Real.cos 2 : ℝ) : ℂ)) ∧
    jostFunction 1 (fun _ => -3) (1 : ℝ) ≠ 0 := by
  obtain ⟨h1, h2⟩ := square_well_solution 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, jostFunction_ne_zero_of_real 1 (fun _ => -3) zero_le_one continuousOn_const
    (fun _ _ => by simp) 1 one_pos⟩
  rw [jostFunction_eq_edge, h1, h2]
  simp

end Coelestis.AdvancedQuantum.CompactSupportRegularSolutionTest
