import Coelestis.AMOPhysics.GPHarmonicLinearGround

/-! # AM-28 · Normalized harmonic-trap witness and exact energy -/

set_option autoImplicit false
open Coelestis.AMOPhysics MeasureTheory

example : 0 < gpLinearTrapGaussian 0 := gp_linear_trap_gaussian_minimizer.1 0

example : (∫ x : ℝ, gpLinearTrapGaussian x ^ 2) = 1 ∧
    gpLinearTrapEnergy gpLinearTrapGaussian (fun x => -x * gpLinearTrapGaussian x) = 1 / 2 := by
  obtain ⟨_, _, _, _, _, _, hNorm, hEnergy⟩ := gp_linear_trap_gaussian_minimizer
  exact ⟨hNorm, hEnergy⟩
