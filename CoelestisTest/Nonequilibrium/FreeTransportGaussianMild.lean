import CoelestisStatements.Nonequilibrium.FreeTransportGaussianMild

/-! A positive-time continuum Maxwell-molecule witness with true sphere measure. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace Coelestis.Nonequilibrium

open BoltzmannGaussian

private abbrev testSphere : Measure Direction3 := (volume : Measure Velocity3).toSphere
private abbrev testVelocity : Velocity3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- At time 1 the freely transported unit Gaussian at x=v=e₁ equals e⁻¹, while
the initial value there equals e⁻². The same actual solution violates the
almost-everywhere upper bound by the frozen initial envelope. -/
example :
    ∃ H : CutoffBoltzmannMildSolution Velocity3 volume testSphere 0 (fun _ => 1),
      H.solution 1 testVelocity testVelocity = Real.exp (-1) ∧
      H.initial testVelocity testVelocity = Real.exp (-2) ∧
      (¬ ∀ᵐ z ∂((volume : Measure Velocity3).prod volume), H.solution 1 z.1 z.2 ≤ H.initial z.1 z.2) := by
  obtain ⟨H, _, _, _, hInitial, hSolution, v, _, hObstruction, _⟩ :=
    free_transport_gaussian_frozen_envelope_obstruction testSphere
      ((volume : Measure Velocity3).toSphere_ne_zero)
      1 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  have hv : ‖testVelocity‖ = 1 := by
    simp [testVelocity, PiLp.norm_single]
  refine ⟨H, ?_, ?_, hObstruction⟩
  · rw [hSolution]
    norm_num [freeTransportGaussian, hv]
  · rw [hInitial]
    norm_num [freeTransportGaussian, hv]

end Coelestis.Nonequilibrium
