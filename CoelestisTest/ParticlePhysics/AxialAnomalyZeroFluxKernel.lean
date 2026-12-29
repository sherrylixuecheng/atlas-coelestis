import Coelestis.ParticlePhysics.AxialAnomalyZeroFluxKernel

/-! The periodic zero-field spinors and zero-mode counts for unit rectangular cells. -/

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

noncomputable section

private instance zeroFluxKernel_unitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private abbrev B : ℝ := 2 * Real.pi
private theorem zeroFlux : (0 : ℝ) * 1 * 1 = 2 * Real.pi * ((0 : ℤ) : ℝ) := by simp
private theorem oneFlux : B * 1 * 1 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by simp
private theorem negTwoFlux : (-2 * B) * 1 * 1 = 2 * Real.pi * ((-2 : ℤ) : ℝ) := by
  push_cast
  ring

example : ∃ w : TorusL2 0 1 1,
    w ∈ LinearMap.ker (l2Dirac 0 1 1) ∧ ‖w‖ = 1 ∧ l2Chirality 0 1 1 w = -w := by
  obtain ⟨w, hOrth, hKer, hChiral, _⟩ := torus_dirac_zero_flux_constant_basis (Lx := 1) (Ly := 1)
  refine ⟨w false, ?_, hOrth.norm_eq_one false, ?_⟩
  · rw [hKer]
    exact Submodule.subset_span ⟨false, rfl⟩
  · simpa using hChiral false

example :
    Module.finrank ℂ ((productZeroModes (l2Dirac 0 1 1) (l2Dirac 0 1 1)).map
      (t4Embed 0 1 1 0 1 1).toLinearMap) = 4 := by
  simpa using (integral_torus_four_dim_cell_zero_modes 0 0 zeroFlux zeroFlux).2.2

example :
    Module.finrank ℂ ((productZeroModes (l2Dirac B 1 1) (l2Dirac 0 1 1)).map
      (t4Embed B 1 1 0 1 1).toLinearMap) = 2 := by
  simpa using (integral_torus_four_dim_cell_zero_modes 1 0 oneFlux zeroFlux).2.2

example :
    Module.finrank ℂ ((productZeroModes (l2Dirac 0 1 1) (l2Dirac (-2 * B) 1 1)).map
      (t4Embed 0 1 1 (-2 * B) 1 1).toLinearMap) = 4 := by
  simpa using (integral_torus_four_dim_cell_zero_modes 0 (-2) zeroFlux negTwoFlux).2.2

end

end CoelestisTest.ParticlePhysics
