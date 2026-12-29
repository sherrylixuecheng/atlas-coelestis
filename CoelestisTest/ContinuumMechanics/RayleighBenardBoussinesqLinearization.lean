import Coelestis.ContinuumMechanics.RayleighBenardBoussinesqLinearization

/-! Examples of conductive hydrostatics and first-order heat advection (FL-20). -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

private def upward : RayleighBoussinesqJet where
  value := ![0, 0, 1, 0, 0]
  time := fun _ => 0
  spatial := fun _ _ => 0
  second := fun _ _ => 0

example (t : ℝ) (x : RayleighBoussinesqPoint) :
    upward.Realizes (fun _ _ => ![0, 0, 1, 0, 0]) t x := by
  refine ⟨fun _ => rfl, fun i => hasDerivAt_const t _, fun i d =>
    ⟨fun _ => 0, fun s => hasDerivAt_const s _, rfl, hasDerivAt_const (x d) _⟩⟩

example : HasDerivAt (fun ε => rayleighBoussinesqHeat
    (rayleighDisturbedJet 2 10 (1/2) ε upward)) (-1) 0 := by
  simpa [rayleighBoussinesqLinearHeat, rayleighBoussinesqLaplacian, upward] using
    (rayleigh_boussinesq_first_variation 2 10 (1/2) upward).2.1

example : (rayleighConductiveJet 2 10 (1/4)).spatial 4 2 = 15 := by
  norm_num [rayleighConductiveJet]

example : rayleighBoussinesqPlate 1 (rayleighDisturbedJet 2 10 1 3 upward) 0 = 3 := by
  norm_num [rayleighBoussinesqPlate, rayleighDisturbedJet, rayleighConductiveJet, upward]

private def lateralTransport : RayleighBoussinesqJet where
  value := ![1, 0, 0, 0, 0]
  time := fun _ => 0
  spatial := fun i d => if i = 3 ∧ d = 0 then 1 else 0
  second := fun _ _ => 0

example : rayleighBoussinesqHeat (rayleighDisturbedJet 2 10 0 3 lateralTransport) = 9 := by
  norm_num [rayleighBoussinesqHeat, rayleighBoussinesqAdvection, rayleighBoussinesqLaplacian,
    rayleighVelocityIndex, rayleighDisturbedJet, rayleighConductiveJet,
    lateralTransport, Fin.sum_univ_three]

end Coelestis.ContinuumMechanics
