import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# NP-04 · Allowed beta-decay phase space and Sargent's rule

In units with c = 1, assume a massless neutrino, negligible nuclear recoil,
an energy-independent transition coefficient K, and no Coulomb distortion.
The input is the radial momentum density K p² (E₀ − E(p))² obtained after
eliminating the neutrino energy. The Jacobian of p(E) = √(E² − m²) gives
the energy density for total electron energy E in the interior of the
physical interval m < E < E₀. In the ideal massless-electron model,
integrating the polynomial spectrum gives Sargent's fifth-power law.
The momentum-density hypothesis excludes the derivation from the weak
Hamiltonian and corrections to the allowed spectrum.
-/

namespace Coelestis.NuclearPhysics

/-- The assumed momentum density in the allowed, recoil-free phase-space model. -/
noncomputable def allowedBetaMomentumDensity (K endpoint mass momentum : ℝ) : ℝ :=
  K * momentum ^ 2 * (endpoint - Real.sqrt (momentum ^ 2 + mass ^ 2)) ^ 2

/-- The Jacobian transforms the momentum density to K p E (E₀ − E)². -/
theorem allowed_beta_energy_density (K endpoint mass energy : ℝ)
    (hmass : 0 ≤ mass) (henergy : energy ∈ Set.Ioo mass endpoint) :
    let momentum := Real.sqrt (energy ^ 2 - mass ^ 2)
    allowedBetaMomentumDensity K endpoint mass momentum *
        deriv (fun E : ℝ => Real.sqrt (E ^ 2 - mass ^ 2)) energy =
      K * momentum * energy * (endpoint - energy) ^ 2 := by
  sorry

/-- The integrated allowed spectrum in the massless-electron model. -/
theorem allowed_beta_sargent_rule (K endpoint : ℝ) (hendpoint : 0 ≤ endpoint) :
    (∫ E in 0..endpoint, allowedBetaMomentumDensity K endpoint 0 E) = K * endpoint ^ 5 / 30 := by
  sorry

end Coelestis.NuclearPhysics
