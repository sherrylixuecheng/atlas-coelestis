import Coelestis.AdvancedQuantum.JostThresholdSimple

set_option autoImplicit false

open Set Complex

namespace Coelestis.AdvancedQuantum

/-- The constant well on `[0, π/2]` has a threshold resonance with derivative `i`. -/
example :
    jostFunction (Real.pi / 2) (fun _ => -1) 0 = 0 ∧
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
  refine ⟨hJost, ?_⟩
  simpa [hValue] using (jostFunction_threshold_simple R _ hR continuousOn_const hJost).1

end Coelestis.AdvancedQuantum
