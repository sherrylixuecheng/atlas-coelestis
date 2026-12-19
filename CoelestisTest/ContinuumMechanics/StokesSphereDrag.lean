import Coelestis.ContinuumMechanics.StokesSphereDrag

namespace Coelestis.ContinuumMechanics

open scoped Real Interval

-- Unit radius, viscosity and speed produce the dimensionless force 6π.
example :
    2 * π * (∫ θ in 0..π, stokesAxialTraction 1 1 1 θ * Real.sin θ) = 6 * π := by
  simpa using stokes_sphere_axial_drag (a := 1) zero_lt_one 1 1

-- In the absence of an incident stream the surface traction vanishes.
example (a μ θ : ℝ) : stokesAxialTraction a μ 0 θ = 0 := by
  have hv : stokesTangentialVelocity a 0 θ = fun _ => 0 := by
    funext r
    simp [stokesTangentialVelocity]
  simp [stokesAxialTraction, hv]

end Coelestis.ContinuumMechanics
