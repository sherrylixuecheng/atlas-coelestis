import Coelestis.ParticlePhysics.AxialAnomalyIntegralT4Closure

/-! Unit cells with a zero-flux plane. We check two zero fields and one zero field paired
with a nonzero field in either plane. -/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics

noncomputable section

private instance zeroFlux_unitPeriod : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

example :
    (transportOp (l2Dirac 0 1 1) UniformSpace.Completion.toComplₗᵢ).IsEssentiallySelfAdjoint :=
  torus_dirac_zero_flux_esa

private abbrev B : ℝ := 2 * Real.pi

private theorem zeroFlux : (0 : ℝ) * 1 * 1 = 2 * Real.pi * ((0 : ℤ) : ℝ) := by simp
private theorem oneFlux : B * 1 * 1 = 2 * Real.pi * ((1 : ℤ) : ℝ) := by simp

example :
    _root_.closure (smoothTwistedT4Graph 0 1 1 0 1 1 (dirac4Field 0 0)) =
      ((transportOp (dirac4 (l2Dirac 0 1 1) (l2Chirality 0 1 1) (l2Dirac 0 1 1))
        (t4Embed 0 1 1 0 1 1)).closure.graph : Set (CellL2Four 1 1 1 1 × CellL2Four 1 1 1 1)) :=
  smooth_twisted_torus_dirac_graph_closure_integral_flux 0 0 zeroFlux zeroFlux

example :
    _root_.closure (smoothTwistedT4Graph B 1 1 0 1 1 (dirac4Field B 0)) =
      ((transportOp (dirac4 (l2Dirac B 1 1) (l2Chirality B 1 1) (l2Dirac 0 1 1))
        (t4Embed B 1 1 0 1 1)).closure.graph : Set (CellL2Four 1 1 1 1 × CellL2Four 1 1 1 1)) :=
  smooth_twisted_torus_dirac_graph_closure_integral_flux 1 0 oneFlux zeroFlux

example :
    _root_.closure (smoothTwistedT4Graph 0 1 1 B 1 1 (dirac4Field 0 B)) =
      ((transportOp (dirac4 (l2Dirac 0 1 1) (l2Chirality 0 1 1) (l2Dirac B 1 1))
        (t4Embed 0 1 1 B 1 1)).closure.graph : Set (CellL2Four 1 1 1 1 × CellL2Four 1 1 1 1)) :=
  smooth_twisted_torus_dirac_graph_closure_integral_flux 0 1 zeroFlux oneFlux

end

end CoelestisTest.ParticlePhysics
