import Coelestis.AdvancedQuantum.JostBoundStateSimple

set_option autoImplicit false

open Set Complex

namespace Coelestis.AdvancedQuantum

/-- Witness: the square well `V = -2` on `[0, 3π/4]` has a bound state at `k = i`
(`φ(i, r) = sin r`, `φ'(R) = cos(3π/4) = -sin(3π/4)`), and this zero of the Jost function is
simple. -/
example :
    jostFunction (Real.pi - Real.pi / 4) (fun _ => -2) (I * (1 : ℝ)) = 0 ∧
      deriv (jostFunction (Real.pi - Real.pi / 4) (fun _ => -2)) (I * (1 : ℝ)) ≠ 0 := by
  let R := Real.pi - Real.pi / 4
  have hR : 0 ≤ R := by dsimp [R]; linarith [Real.pi_pos]
  have hSolution := regularSolution_unique R (fun _ => -2) hR continuousOn_const (I * (1 : ℝ))
    (fun r => (Real.sin r : ℂ)) (fun r => (Real.cos r : ℂ)) (by simp) (by simp)
    (fun r _ => (Real.hasDerivAt_sin r).ofReal_comp.hasDerivWithinAt)
    (fun r _ => by
      have h := (Real.hasDerivAt_cos r).ofReal_comp.hasDerivWithinAt (s := Icc 0 R)
      convert h using 1
      simp only [Complex.ofReal_one, mul_one, I_sq, Complex.ofReal_neg]
      ring)
    R ⟨hR, le_rfl⟩
  have hJost : jostFunction R (fun _ => -2) (I * (1 : ℝ)) = 0 := by
    rw [jostFunction_imaginary_eq_zero_iff, ← hSolution.1, ← hSolution.2]
    simp [R, Real.sin_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine ⟨hJost, ?_⟩
  exact jostFunction_bound_state_simple R _ hR continuousOn_const (fun _ _ => by simp) 1 one_pos
    hJost

/-- Known answer: at the threshold resonance of the constant well `V = -1` on `[0, π/2]`
(`φ(0, r) = sin r`), the derivative formula gives `F'(0) = i`, the QA-63 value `i φ(0, R)`. -/
example :
    HasDerivAt (jostFunction (Real.pi / 2) (fun _ => -1)) I 0 := by
  let R := Real.pi / 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hSolution := regularSolution_unique R (fun _ => -1) hR continuousOn_const 0
    (fun r => (Real.sin r : ℂ)) (fun r => (Real.cos r : ℂ)) (by simp) (by simp)
    (fun r _ => (Real.hasDerivAt_sin r).ofReal_comp.hasDerivWithinAt)
    (fun r _ => by simpa using (Real.hasDerivAt_cos r).ofReal_comp.hasDerivWithinAt)
    R ⟨hR, le_rfl⟩
  have hValue : regularSolution R (fun _ => -1) 0 R = 1 := by
    simpa [R, Real.sin_pi_div_two] using hSolution.1.symm
  have hSlope : regularSolutionDeriv R (fun _ => -1) 0 R = 0 := by
    simpa [R, Real.cos_pi_div_two] using hSolution.2.symm
  have hJost : jostFunction R (fun _ => -1) 0 = 0 := by simp [jostFunction, hSlope]
  simpa [hValue] using jostFunction_zero_hasDerivAt R _ hR continuousOn_const 0 hJost

/-- Known answer for the energy Wronskian: for `V = -1` on `[0, π/2]`, `φ(0, r) = sin r` and
`φ(i, r) = r`, so the identity at `k = 0`, `q = i` gives `∫₀^{π/2} r sin r dr = 1`. -/
example : (∫ r in (0 : ℝ)..Real.pi / 2, (Real.sin r : ℂ) * (r : ℂ)) = 1 := by
  let R := Real.pi / 2
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hS0 := regularSolution_unique R (fun _ => -1) hR continuousOn_const 0
    (fun r => (Real.sin r : ℂ)) (fun r => (Real.cos r : ℂ)) (by simp) (by simp)
    (fun r _ => (Real.hasDerivAt_sin r).ofReal_comp.hasDerivWithinAt)
    (fun r _ => by simpa using (Real.hasDerivAt_cos r).ofReal_comp.hasDerivWithinAt)
  have hSI := regularSolution_unique R (fun _ => -1) hR continuousOn_const I
    (fun r => (r : ℂ)) (fun _ => 1) (by simp) rfl
    (fun r _ => by simpa using (hasDerivAt_id r).ofReal_comp.hasDerivWithinAt (s := Icc 0 R))
    (fun r _ => by
      have h := (hasDerivAt_const r (1 : ℂ)).hasDerivWithinAt (s := Icc 0 R)
      convert h using 1
      simp [I_sq])
  have h := regularSolution_energy_wronskian R (fun _ => -1) hR continuousOn_const 0 I
  have hcongr : (∫ r in (0 : ℝ)..R,
      regularSolution R (fun _ => -1) 0 r * regularSolution R (fun _ => -1) I r) =
      ∫ r in (0 : ℝ)..R, (Real.sin r : ℂ) * (r : ℂ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hR] at hr
    simp only [← (hS0 r hr).1, ← (hSI r hr).1]
  rw [hcongr, ← (hS0 R ⟨hR, le_rfl⟩).1, ← (hS0 R ⟨hR, le_rfl⟩).2, ← (hSI R ⟨hR, le_rfl⟩).1,
    ← (hSI R ⟨hR, le_rfl⟩).2] at h
  simp [R, Real.sin_pi_div_two, Real.cos_pi_div_two, I_sq] at h
  simp only [Complex.ofReal_sin]
  exact h.symm

end Coelestis.AdvancedQuantum
