import CoelestisStatements.ContinuumMechanics.RayleighBenardBoussinesqLinearization
import CoelestisStatements.ContinuumMechanics.RayleighBenardOnset
import CoelestisStatements.ContinuumMechanics.RayleighBenardCriticalEvolution
import CoelestisStatements.ContinuumMechanics.RayleighBenardPlanarModes
import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousOnsetAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousGeneralWeakAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousSmoothTestAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardContinuousWellPosedAssembly
import CoelestisStatements.ContinuumMechanics.RayleighBenardSpatialClassicalAssembly

/-!
# FL-20 · Free–free Rayleigh–Bénard onset

The nonlinear conductive-state first variation, the normal-mode onset
and exchange of stabilities, the continuous-horizontal initial-value
theory and growth estimates, and the periodic classical flow are available
from the imports. The critical normal mode is also reconstructed here as
a nonzero stationary Cartesian disturbance with velocity, temperature and
pressure, independent of the second horizontal coordinate. The separate
continuous-horizontal L² result describes the trivial stationary active
kernel at the same threshold.

The physical weak identities hold for `RayleighSmoothPeriodicTest` on the
period-two reflected layer. Its Schwartz horizontal profiles have uniformly
compact support, vanish outside the open time interval, and include their
first two periodic vertical derivatives and their time derivative in
horizontal L¹.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- At the free–free threshold, the fundamental stationary normal mode is
a nonzero real Cartesian plane wave on the unit-height layer. The second
horizontal velocity is zero, and the fields are independent of that
horizontal coordinate. The velocity and temperature satisfy both plate
conditions, and the disturbance pressure satisfies the
pressure Poisson equation. -/
theorem rayleigh_benard_critical_cartesian_plane_mode (Pr : ℝ) :
    let k := Real.pi / Real.sqrt 2
    let Ra := 27 * Real.pi ^ 4 / 4
    let q := k ^ 2 + Real.pi ^ 2
    let u := fun x z => -(Real.pi / k) * q * Real.sin (k * x) * Real.cos (Real.pi * z)
    let w := fun x z => q * Real.cos (k * x) * Real.sin (Real.pi * z)
    let θ := fun x z => Real.cos (k * x) * Real.sin (Real.pi * z)
    let p := fun x z => -(Real.pi * Pr * Ra / q) * Real.cos (k * x) * Real.cos (Real.pi * z)
    (∀ x z, deriv (fun y => u y z) x + deriv (w x) z = 0 ∧
      -deriv (fun y => p y z) x + Pr * rayleighPlanarLaplacian u x z = 0 ∧
      -deriv (p x) z + Pr * rayleighPlanarLaplacian w x z + Pr * Ra * θ x z = 0 ∧
      rayleighPlanarLaplacian θ x z + w x z = 0 ∧
      rayleighPlanarLaplacian p x z = Pr * Ra * deriv (θ x) z) ∧
    (∀ x, w x 0 = 0 ∧ w x 1 = 0 ∧ θ x 0 = 0 ∧ θ x 1 = 0 ∧
      deriv (u x) 0 = 0 ∧ deriv (u x) 1 = 0) ∧ θ 0 (1/2) = 1 := by
  sorry

end Coelestis.ContinuumMechanics
